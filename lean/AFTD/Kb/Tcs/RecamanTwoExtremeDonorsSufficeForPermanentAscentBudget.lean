import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanPermanentAscentFloorReadingSpacing
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity
import AFTD.Kb.Tcs.RecamanProgramAllSuffixWitnesses
import AFTD.Kb.Tcs.RecamanSharpBlockLanguageScore
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.RecamanArbitrarySharpBlockConcatenation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.V

/-!
# recaman_two_extreme_donors_suffice_for_permanent_ascent_budget

Topic: combinatorics   Node: 5ddd6fbcd98c

Provenance: original. Related work: OP-2872; arXiv:2612.03291v1 §§7, 9.2. AFTD permanent-ascent method and 57076, 57089, 57091.

Take any finite Boolean word y of unit steps from zero, true for a rise and false for a descent, with every prefix height RecamanWordInterface.atHeight y i nonnegative for i ≤ y.length and final height RecamanWordInterface.atHeight y y.length strictly positive. Write score(p,y) for RecamanSharp.score p y, the number of rise positions in y with some signed-area witness in the word p followed by y. There exists a list l of natural numbers each equal to 3, equal to 8, or at least 13 such that RecamanFullImports.sums (1::l), the set of partial sums including zero, equals zero adjoined to the floor demand set RecamanWordInterface.demands y. Put F = length(1::l) and C = RecamanFullImports.total (1::l), pricing the initial 1 at one and gaps 3, 8 and at least 13 at three, two and one respectively. For every Boolean word x with each height RecamanSharp.path x i at most its final height RecamanSharp.path x (Fin.last x.length), let n count descents from this final height, so n is the cardinality of RecamanWordInterface.roofDown x. For any natural numbers m and D, if (m+1)·2^score([],y) ≤ 2^D and (m+1)·2^(score([],y)+F) ≤ (C+1)·2^D, then (m+1)·2^score(x++[true],y) ≤ (n+1)·2^D.
-/

namespace RecamanFullImports

def fee (g : Nat) : Nat :=
  if g=3 ∨ g=6 then 3 else if g=2 ∨ g=5 ∨ g=8 ∨ g=11 then 2 else 1
def primitive (g : Nat) : Prop := g=1 ∨ g=3 ∨ g=8 ∨ 13≤g
def total (l : List Nat) : Nat := (l.map fee).sum
def penalty (k : Nat) := 3*k+2*(k/2)

theorem cost_min (g : Nat) : 1≤fee g := by unfold fee;split_ifs <;> omega
theorem cost_max (g : Nat) : fee g≤3 := by unfold fee;split_ifs <;> omega
theorem combine_two (x y : Nat) (p : primitive x) (q : primitive y) :
    fee x+fee y≤fee (x+y)+3 := by
  rcases p with h|h|h|h <;> rcases q with z|z|z|z <;> unfold fee <;> split_ifs <;> omega

theorem total_bound (l : List Nat) : total l ≤ 3*l.length := by
  induction l with
  | nil => decide
  | cons h t ih =>
    change fee h+total t ≤ 3*(t.length+1)
    have := cost_max h;omega

theorem total_append (a b : List Nat) : total (a++b)=total a+total b := by simp [total]
theorem penalty_add (a b : Nat) : penalty a+penalty b≤penalty (a+b) := by unfold penalty;omega

theorem price_chunk (x : Nat) (xs : List Nat) (p : ∀ v∈x::xs, primitive v) :
    total (x::xs) ≤ fee (x::xs).sum+penalty xs.length := by
  cases xs with
  | nil => simp [total,penalty]
  | cons y ys =>
    cases ys with
    | nil =>
      have := combine_two x y (p _ (by simp)) (p _ (by simp))
      simpa [total,penalty] using this
    | cons z zs =>
      have maxC:=total_bound (x::y::z::zs)
      have minC:=cost_min (x::y::z::zs).sum
      simp only [List.length_cons] at maxC ⊢
      unfold penalty
      omega

def chosen : List (List Nat) → Nat
  | [] => 0
  | r::rs => fee r.sum+chosen rs
def missed : List (List Nat) → Nat
  | [] => 0
  | r::rs => r.length-1+missed rs

theorem selected_le (rs : List (List Nat)) : rs.length≤chosen rs := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    change rs.length+1≤fee r.sum+chosen rs
    have :=cost_min r.sum;omega

theorem grouped (rs : List (List Nat)) (nz : ∀ r∈rs, r≠[])
    (good : ∀ r∈rs, ∀ v∈r, primitive v) :
    rs.flatten.length=rs.length+missed rs ∧ total rs.flatten≤chosen rs+penalty (missed rs) := by
  induction rs with
  | nil => simp [missed,chosen,total,penalty]
  | cons r rs ih =>
    obtain ⟨len,base⟩:=ih (fun s hs => nz _ (by simp [hs])) (fun s hs => good _ (by simp [hs]))
    cases r with
    | nil => exact False.elim (nz [] (by simp) rfl)
    | cons x xs =>
      have sub:=price_chunk x xs (good _ (by simp))
      have add:=penalty_add xs.length (missed rs)
      simp only [List.flatten_cons,List.length_append,List.length_cons,missed,chosen,Nat.add_sub_cancel,total_append]
      omega

theorem fullcost (rs : List (List Nat)) (last : List Nat) (nz : ∀ r∈rs, r≠[])
    (good : ∀ r∈rs, ∀ v∈r, primitive v) :
    let F:=(rs.flatten++last).length
    let j:=rs.length
    j≤F ∧ total (rs.flatten++last) ≤ chosen rs+penalty (F-j) := by
  obtain ⟨len,h⟩:=grouped rs nz good
  have lim:=total_bound last
  have add:=penalty_add (missed rs) last.length
  have small : 3*last.length≤penalty last.length := by unfold penalty;omega
  simp only [List.length_append,total_append,len]
  rw [show rs.length+missed rs+last.length-rs.length=missed rs+last.length by omega]
  constructor <;> omega

theorem exp_enough {k : Nat} (h : 2≤k) : 4*k+3≤3*2^k := by
  induction k,h using Nat.le_induction with
  | base => decide
  | succ v h ih => rw [pow_succ];omega

theorem full_dominates {F j C n : Nat} (two : 2≤j) (jF : j≤F) (jn : j≤n)
    (bound : C≤n+penalty (F-j)) : 2^j*(C+1) ≤ 2^F*(n+1) := by
  let k:=F-j
  have jk : j+k=F := by dsimp [k];omega
  have local' : C+1≤2^k*(n+1) := by
    change C≤n+penalty k at bound
    by_cases zero : k=0
    · have fixed : penalty k=0 := by rw [zero];rfl
      rw [zero,pow_zero,one_mul];omega
    by_cases one : k=1
    · have fixed : penalty k=3 := by rw [one];rfl
      rw [one,pow_one];omega
    have big := exp_enough (k:=k) (by omega)
    have p : 1≤(2:Nat)^k := Nat.one_le_pow _ _ (by decide)
    have b : penalty k≤4*k := by unfold penalty;omega
    have n2 : n=2+(n-2) := by omega
    have more := Nat.mul_le_mul_right (n-2) p
    have expand : 2^k*(n+1)=3*2^k+2^k*(n-2) := by
      conv_lhs => rw [n2]
      ring
    rw [expand];omega
  have a:=Nat.mul_le_mul_left (2^j) local'
  rwa [←Nat.mul_assoc,←pow_add,jk] at a

theorem endpoint_test {j F n C m I D : Nat} (jF : j≤F) (jn : j≤n) (b : C≤n+penalty (F-j))
    (empty : (m+1)*2^I≤2^D) (full : (m+1)*2^(I+F)≤(C+1)*2^D) :
    (m+1)*2^(I+j)≤(n+1)*2^D := by
  by_cases two : 2≤j
  · have comp:=full_dominates two jF jn b
    apply Nat.le_of_mul_le_mul_right (c:=2^F) _ (by positivity)
    calc
      ((m+1)*2^(I+j))*2^F = ((m+1)*2^(I+F))*2^j := by rw [pow_add,pow_add];ring
      _ ≤ ((C+1)*2^D)*2^j := Nat.mul_le_mul_right _ full
      _ = (2^j*(C+1))*2^D := by ring
      _ ≤ (2^F*(n+1))*2^D := Nat.mul_le_mul_right _ comp
      _ = _ := by ring
  · have small : 2^j≤n+1 := by interval_cases j <;> norm_num <;> omega
    rw [pow_add,←Nat.mul_assoc]
    calc
      _ ≤ 2^D*(n+1) := Nat.mul_le_mul empty small
      _ = _ := Nat.mul_comm _ _

theorem enough_for_empty {F : Nat} (hf : 3≤F) : 3*F≤2^F+1 := by
  induction F,hf using Nat.le_induction with
  | base => decide
  | succ f h ih => rw [pow_succ];omega

theorem full_only {F C m I D : Nat} (many : 3≤F) (cost : C+2≤3*F)
    (full : (m+1)*2^(I+F)≤(C+1)*2^D) : (m+1)*2^I≤2^D := by
  have g:=enough_for_empty many
  have h : C+1≤2^F := by omega
  have e:=full.trans (Nat.mul_le_mul_right (2^D) h)
  rw [pow_add,←Nat.mul_assoc,Nat.mul_comm (2^F)] at e
  exact Nat.le_of_mul_le_mul_right e (by positivity)
end RecamanFullImports

namespace RecamanFullImports
open RecamanExcursionBand RecamanCeilingStock

def donorGap (g : Nat) := g=1 ∨ g=4 ∨ g=7 ∨ g=9 ∨ g=10 ∨ 12≤g
def sums : List Nat → Finset Nat
  | [] => {0}
  | a::as => insert 0 ((sums as).image (fun v => a+v))

theorem ledger {N : Nat} (w : Walk N) (c : Nat) (cn : c≤N) (hc : w.h c=0)
    (roof : ∀ i≤c, w.h i≤0) :
    ∃ gs : List Nat, (∀ v∈gs, donorGap v) ∧ sums gs=readings w c := by
  classical
  induction c using Nat.strong_induction_on with
  | h c ih =>
    let P:=(Finset.range c).filter (fun t => w.h t=0)
    by_cases ne : P.Nonempty
    · let p:=P.max' ne
      have mem : p∈P := Finset.max'_mem P ne
      obtain ⟨lt0,hp⟩:=Finset.mem_filter.mp mem
      have pc:=Finset.mem_range.mp lt0
      have inside (t : Nat) (pt : p<t) (tc : t<c) : w.h t<0 := by
        by_contra! no
        have upper:=roof t tc.le
        have tm : t∈P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr tc,by omega⟩
        exact pt.not_ge (Finset.le_max' P t tm)
      have far : p+1<c := by
        by_contra! no
        have eq : p+1=c := by omega
        have step:=w.edge p (by omega)
        rw [eq,hc,hp] at step;omega
      let g:=(w.a p 0-w.a c 0).toNat
      have shape:=gap_shape w far cn hp hc inside
      have gv : donorGap g := by unfold donorGap g;dsimp at shape;omega
      obtain ⟨gs,vg,sg⟩:=ih p pc (pc.le.trans cn) hp (fun i hi => roof i (hi.trans pc.le))
      refine ⟨g::gs,?_,?_⟩
      · intro v h
        rcases List.mem_cons.mp h with e|h
        · exact e ▸ gv
        · exact vg _ h
      · change insert 0 ((sums gs).image (fun q => g+q))=readings w c
        rw [sg]
        apply Finset.ext
        intro k
        constructor
        · intro km
          rcases Finset.mem_insert.mp km with eq|km
          · subst k
            exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hc⟩,by simp⟩
          · obtain ⟨v,vm,rfl⟩:=Finset.mem_image.mp km
            obtain ⟨t,tm,td⟩:=Finset.mem_image.mp vm
            obtain ⟨ltp,ht⟩:=Finset.mem_filter.mp tm
            have tp : t≤p := by have :=Finset.mem_range.mp ltp;omega
            have a:=falls w cn roof tp pc.le
            have b:=falls w cn roof pc.le (le_refl c)
            refine Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ht⟩,?_⟩
            change (w.a t 0-w.a p 0).toNat=v at td
            change (w.a t 0-w.a c 0).toNat=(w.a p 0-w.a c 0).toNat+v
            omega
        · intro km
          obtain ⟨t,tm,td⟩:=Finset.mem_image.mp km
          obtain ⟨ltc,ht⟩:=Finset.mem_filter.mp tm
          have tc : t≤c := by have :=Finset.mem_range.mp ltc;omega
          by_cases eq : t=c
          · subst t
            have zero : k=0 := by simpa using td.symm
            exact Finset.mem_insert.mpr (Or.inl zero)
          · have tm : t∈P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ht⟩
            have tp : t≤p := Finset.le_max' P t tm
            have a:=falls w cn roof tp pc.le
            have b:=falls w cn roof pc.le (le_refl c)
            apply Finset.mem_insert.mpr;right
            refine Finset.mem_image.mpr ⟨(w.a t 0-w.a p 0).toNat,Finset.mem_image.mpr
              ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ht⟩,rfl⟩,?_⟩
            change (w.a t 0-w.a c 0).toNat=k at td
            change (w.a p 0-w.a c 0).toNat+(w.a t 0-w.a p 0).toNat=k
            omega
    · refine ⟨[],by simp,?_⟩
      apply Finset.ext
      intro k
      change k∈({0}:Finset Nat) ↔ _
      constructor
      · intro km
        have z : k=0 := Finset.mem_singleton.mp km
        subst k
        exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hc⟩,by simp⟩
      · intro km
        obtain ⟨t,tm,td⟩:=Finset.mem_image.mp km
        obtain ⟨ltc,ht⟩:=Finset.mem_filter.mp tm
        have tc : t≤c := by have :=Finset.mem_range.mp ltc;omega
        have eq : t=c := by
          by_contra neq
          exact ne ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ht⟩⟩
        subst t
        exact Finset.mem_singleton.mpr (by simpa using td.symm)

theorem sums_card (l : List Nat) (pos : ∀ a∈l, 0<a) : (sums l).card=l.length+1 := by
  induction l with
  | nil => simp [sums]
  | cons a l ih =>
    have ap:=pos a (by simp)
    have inj : Function.Injective (fun t : Nat => a+t) := by intro i j e;change a+i=a+j at e;omega
    have nz : 0∉(sums l).image (fun t => a+t) := by
      intro h;obtain ⟨v,_,e⟩:=Finset.mem_image.mp h;omega
    rw [sums,Finset.card_insert_of_notMem nz,Finset.card_image_of_injective _ inj,ih (fun v hv => pos _ (by simp [hv]))]
    rfl

theorem cost_donor (l : List Nat) (nz : l≠[]) (d : ∀ a∈l, donorGap a) :
    fee l.sum ≤ l.length := by
  cases l with
  | nil => contradiction
  | cons a l =>
    cases l with
    | nil =>
      have :=d a (by simp)
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero,List.length_cons,List.length_nil]
      unfold donorGap at this;unfold fee;split_ifs <;> omega
    | cons b l =>
      cases l with
      | nil =>
        have ha:=d a (by simp)
        have hb:=d b (by simp)
        simp only [List.sum_cons,List.sum_nil,Nat.add_zero,List.length_cons,List.length_nil]
        unfold donorGap at ha hb;unfold fee;split_ifs <;> omega
      | cons c l =>
        exact (cost_max _).trans (by simp)
end RecamanFullImports

namespace RecamanFullImports

theorem sums_mem (l : List Nat) (v : Nat) : v∈sums l ↔ ∃ a b : List Nat, l=a++b ∧ a.sum=v := by
  induction l generalizing v with
  | nil =>
    simp only [sums,Finset.mem_singleton]
    constructor
    · intro eq;exact ⟨[],[],rfl,eq.symm⟩
    · rintro ⟨a,b,e,z⟩
      have ls:=congrArg List.length e
      simp only [List.length_nil,List.length_append] at ls
      have a0:=List.length_eq_zero_iff.mp (show a.length=0 by omega)
      subst a;exact z.symm
  | cons x l ih =>
    constructor
    · intro vmem
      rcases Finset.mem_insert.mp vmem with eq|mem
      · exact ⟨[],x::l,rfl,eq.symm⟩
      · obtain ⟨k,km,rfl⟩:=Finset.mem_image.mp mem
        obtain ⟨a,b,e,z⟩:=(ih k).mp km
        exact ⟨x::a,b,by simp [e],by simp [z]⟩
    · rintro ⟨a,b,e,z⟩
      cases a with
      | nil => exact Finset.mem_insert.mpr (Or.inl z.symm)
      | cons t a =>
        have te:=List.cons.inj e
        obtain ⟨rfl,h⟩:=te
        apply Finset.mem_insert.mpr;right
        exact Finset.mem_image.mpr ⟨a.sum,(ih _).mpr ⟨a,b,h,rfl⟩,z⟩

theorem sums_append (a b : List Nat) : sums (a++b)=sums a ∪ (sums b).image (fun k => a.sum+k) := by
  induction a with
  | nil =>
    simp only [List.nil_append,sums,List.sum_nil,Nat.zero_add,Finset.image_id']
    have z : 0∈sums b := (sums_mem b 0).mpr ⟨[],b,rfl,rfl⟩
    simp [z]
  | cons x a ih =>
    simp only [List.cons_append,sums,ih,Finset.image_union,Finset.image_image,List.sum_cons]
    ext v
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_image,Function.comp_apply]
    simp only [Nat.add_assoc,or_assoc]

theorem sums_le {l : List Nat} {v : Nat} (h : v∈sums l) : v≤l.sum := by
  obtain ⟨a,b,rfl,rfl⟩:=(sums_mem l v).mp h
  simp

def common (d g : List Nat) := (sums d∩sums g).erase 0
theorem common_card (d g : List Nat) (pg : ∀ a∈g, 0<a) : (common d g).card≤g.length := by
  have zs : 0∈sums g := (sums_mem g 0).mpr ⟨[],g,rfl,rfl⟩
  have sub : common d g⊆(sums g).erase 0 := Finset.erase_subset_erase _ Finset.inter_subset_right
  have h:=Finset.card_le_card sub
  rw [Finset.card_erase_of_mem zs,sums_card g pg] at h
  omega

theorem common_after (a b d g : List Nat) (r : Nat) (ar : a.sum=r) (br : b.sum=r)
    (minr : ∀ v∈common (a++d) (b++g), r≤v) :
    (common (a++d) (b++g)).card≤(common d g).card+1 := by
  classical
  let S:=common (a++d) (b++g)
  let V:=(common d g).image (fun z => r+z)
  have sub : S⊆insert r V := by
    intro v hv
    by_cases eq : v=r
    · exact Finset.mem_insert.mpr (Or.inl eq)
    have lt : r<v := lt_of_le_of_ne (minr v hv) (Ne.symm eq)
    obtain ⟨_,iv⟩:=Finset.mem_erase.mp hv
    obtain ⟨dm,gm⟩:=Finset.mem_inter.mp iv
    rw [sums_append] at dm gm
    have member (c w : List Nat) (cs : c.sum=r) (vv : v∈sums c ∪ (sums w).image (fun k => c.sum+k)) :
        v-r∈sums w := by
      rcases Finset.mem_union.mp vv with pre|post
      · have :=sums_le pre;omega
      · obtain ⟨k,km,sum⟩:=Finset.mem_image.mp post
        have eq : v-r=k := by omega
        simpa [eq] using km
    apply Finset.mem_insert.mpr;right
    exact Finset.mem_image.mpr ⟨v-r,Finset.mem_erase.mpr ⟨by omega,Finset.mem_inter.mpr
      ⟨member a d ar dm,member b g br gm⟩⟩,by omega⟩
  have lim:= (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  exact lim.trans (Nat.add_le_add_right Finset.card_image_le 1)

theorem penalty_mono {x y : Nat} (h : x≤y) : penalty x≤penalty y := by unfold penalty;omega
theorem compare (g d : List Nat) (gp : ∀ t∈g, primitive t) (dp : ∀ t∈d, donorGap t) :
    total g ≤ d.length+penalty (g.length-(common d g).card) := by
  classical
  generalize hlen : g.length=L
  induction L using Nat.strong_induction_on generalizing g d with
  | h L ih =>
    by_cases ne : (common d g).Nonempty
    · let r:=(common d g).min' ne
      have rm:=Finset.min'_mem (common d g) ne
      change r∈common d g at rm
      obtain ⟨rpos,cm⟩:=Finset.mem_erase.mp rm
      obtain ⟨dm,gm⟩:=Finset.mem_inter.mp cm
      obtain ⟨a,dt,ds,ar⟩:=(sums_mem _ _).mp dm
      obtain ⟨b,gt,gs,br⟩:=(sums_mem _ _).mp gm
      have da : a≠[] := by intro e;rw [e] at ar;simp at ar;omega
      have gb : b≠[] := by intro e;rw [e] at br;simp at br;omega
      have lx : 0<b.length := List.length_pos_iff.mpr gb
      have up (v : Nat) (mem : v∈common (a++dt) (b++gt)) : r≤v :=
        Finset.min'_le _ _ (by simpa only [←ds,←gs] using mem)
      have step:=common_after a b dt gt r ar br up
      have g1 : ∀ t∈b, primitive t := fun t m => gp t (by rw [gs];exact List.mem_append_left _ m)
      have g2 : ∀ t∈gt, primitive t := fun t m => gp t (by rw [gs];exact List.mem_append_right _ m)
      have d1 : ∀ t∈a, donorGap t := fun t m => dp t (by rw [ds];exact List.mem_append_left _ m)
      have d2 : ∀ t∈dt, donorGap t := fun t m => dp t (by rw [ds];exact List.mem_append_right _ m)
      have lg : b.length+gt.length=L := by simpa only [gs,List.length_append] using hlen
      have tail:=ih gt.length (by omega) gt dt g2 d2 rfl
      have chunk : total b ≤ fee b.sum+penalty (b.length-1) := by
        cases b with
        | nil => contradiction
        | cons x xs => simpa using price_chunk x xs g1
      have cheap:=cost_donor a da d1
      rw [ar,←br] at cheap
      have jt:=common_card dt gt (fun t ht => by have p:=g2 t ht;unfold primitive at p;omega)
      have hskip : b.length-1+(gt.length-(common dt gt).card) ≤ L-(common d g).card := by
        rw [←ds,←gs] at step;omega
      have hpen := (penalty_add (b.length-1) (gt.length-(common dt gt).card)).trans (penalty_mono hskip)
      rw [gs,total_append,ds,List.length_append]
      rw [←ds,←gs]
      omega
    · have nil : common d g=∅ := Finset.not_nonempty_iff_eq_empty.mp ne
      rw [nil,Finset.card_empty,Nat.sub_zero]
      have b:=total_bound g
      unfold penalty
      omega
end RecamanFullImports

namespace RecamanWordInterface
open RecamanProgram RecamanSharp RecamanFullImports RecamanExcursionBand

def negativeWalk (y : List Bool) : Walk y.length where
  h := fun i => -atHeight y i
  a := fun i r => -(sig (y.take i)).2-i*(r:Int)
  good := fun _ => false
  edge := by
    intro i hi
    have e:=nextH y i hi
    cases b : y[i]?.getD false <;> simp [b] at e <;> omega
  areaStep := by
    intro i hi r
    have e:=congrArg Prod.snd (step_values y ⟨i,hi⟩)
    change (sig (y.take (i+1))).2=(sig (y.take i)).2+(sig (y.take i)).1 at e
    rw [e];unfold atHeight;push_cast;ring
  witness := by simp

theorem floor_gap_shape (y : List Bool) {p t : Nat} (far : p+1<t) (ty : t≤y.length)
    (hp : atHeight y p=0) (ht : atHeight y t=0) (inside : ∀ i : Nat, p < i → i < t → 0 < atHeight y i) :
    let g:=readAt y t-readAt y p
    g=3 ∨ g=8 ∨ 13≤g := by
  let w:=negativeWalk y
  have z1 : w.h p=0 := by change -atHeight y p=0;omega
  have z2 : w.h t=0 := by change -atHeight y t=0;omega
  have inter (i : Nat) (pi : p < i) (it : i < t) : w.h i<0 := by change -atHeight y i<0;have :=inside i pi it;omega
  obtain ⟨⟨e,a⟩,phys,time⟩:=Phys.excursionMoment w far ty z1 z2 inter
  have q:=time 1
  have l:=phys.2
  change 2*a+e≤e*e at l
  change (-(sig (y.take p)).2-(p:Int)*1)-(-(sig (y.take t)).2-(t:Int)*1)=
    (((1+2*1)*1+(3+2*1)*e+2*a:Nat):Int) at q
  push_cast at q
  dsimp only [readAt]
  by_cases low : e≤1
  · interval_cases e <;> norm_num at * <;> omega
  · omega

end RecamanWordInterface

namespace RecamanWordInterface
open RecamanProgram RecamanSharp RecamanFullImports
def levelRead (y : List Bool) (c : Nat) :=
  ((Finset.range (c+1)).filter (fun t => atHeight y t=0)).image (fun t => (readAt y t).toNat)

theorem level_split (y : List Bool) {p c : Nat} (pc : p<c) (hc : atHeight y c=0)
    (last : ∀ t<c, atHeight y t=0 → t≤p) :
    levelRead y c=insert (readAt y c).toNat (levelRead y p) := by
  ext v
  constructor
  · intro h
    obtain ⟨t,tm,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨tl,tz⟩:=Finset.mem_filter.mp tm
    have bound:=Finset.mem_range.mp tl
    by_cases eq : t=c
    · simp [eq]
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := last t (by omega) tz;omega),tz⟩,rfl⟩))
  · intro h
    rcases Finset.mem_insert.mp h with eq|hl
    · subst v
      exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hc⟩,rfl⟩
    · obtain ⟨t,tm,rfl⟩:=Finset.mem_image.mp hl
      obtain ⟨tl,tz⟩:=Finset.mem_filter.mp tm
      have bound:=Finset.mem_range.mp tl
      exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),tz⟩,rfl⟩

theorem sums_last (l : List Nat) (q : Nat) : sums (l++[q])=insert (l.sum+q) (sums l) := by
  induction l with
  | nil =>
    ext v
    simp [sums,or_comm]
  | cons a l ih =>
    simp only [List.cons_append,sums,ih,Finset.image_insert,List.sum_cons,Nat.add_assoc]
    apply Finset.insert_comm

theorem ledger_at (y : List Bool) (pos : ∀ i≤y.length, 0≤atHeight y i)
    (c : Nat) (cy : c≤y.length) (zero : atHeight y c=0) :
    ∃ l : List Nat, (∀ v∈l, v=3 ∨ v=8 ∨ 13≤v) ∧ 1+l.sum=(readAt y c).toNat ∧
      sums (1::l)=insert 0 (levelRead y c) := by
  classical
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases cz : c=0
    · subst c
      refine ⟨[],by simp,rfl,?_⟩
      have start : atHeight y 0=0 := rfl
      have read : readAt y 0=1 := rfl
      simp [levelRead,sums,Finset.range_one,Finset.filter_singleton,start,read]
    let P:=(Finset.range c).filter (fun t => atHeight y t=0)
    have z : 0∈P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),rfl⟩
    let p:=P.max' ⟨0,z⟩
    have pm : p∈P := Finset.max'_mem P _
    obtain ⟨ltc,pz⟩:=Finset.mem_filter.mp pm
    have pc:=Finset.mem_range.mp ltc
    have prev (t : Nat) (tc : t<c) (tz : atHeight y t=0) : t≤p :=
      Finset.le_max' P t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr tc,tz⟩)
    have far : p+1<c := by
      by_contra! no
      have eq : p+1=c := by omega
      have step:=nextH y p (by omega)
      rw [eq,pz,zero] at step
      split at step <;> omega
    have inside (t : Nat) (pt : p<t) (tc : t<c) : 0<atHeight y t := by
      have zt:=pos t (by omega)
      by_contra! no
      exact pt.not_ge (prev t tc (by omega))
    let q:=(readAt y c-readAt y p).toNat
    have shape:=floor_gap_shape y far cy pz zero inside
    dsimp only at shape
    have qs : q=3 ∨ q=8 ∨ 13≤q := by dsimp [q];omega
    obtain ⟨ls,good,sum,all⟩:=ih p pc (pc.le.trans cy) pz
    have rp:=read_pos y pos p (pc.le.trans cy)
    have rc:=read_pos y pos c cy
    have add : 1+ls.sum+q=(readAt y c).toNat := by dsimp [q];omega
    refine ⟨ls++[q],?_,?_,?_⟩
    · intro v vm
      rcases List.mem_append.mp vm with ll|qq
      · exact good v ll
      · have eq:=List.mem_singleton.mp qq;exact eq ▸ qs
    · simp [List.sum_append] at *;omega
    · change sums ((1::ls)++[q])=_
      rw [sums_last,all,level_split y pc zero prev]
      change insert (1+ls.sum+q) (insert 0 (levelRead y p))=_
      rw [add,Finset.insert_comm]

theorem receiver_ledger (y : List Bool) (pos : ∀ i≤y.length, 0≤atHeight y i)
    (high : 0<atHeight y y.length) :
    ∃ l : List Nat, (∀ v∈l, v=3 ∨ v=8 ∨ 13≤v) ∧ sums (1::l)=insert 0 (demands y) := by
  classical
  let P:=(Finset.range (y.length+1)).filter (fun t => atHeight y t=0)
  have z : 0∈P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),rfl⟩
  let c:=P.max' ⟨0,z⟩
  have cm : c∈P := Finset.max'_mem P _
  obtain ⟨cr,cz⟩:=Finset.mem_filter.mp cm
  have cy : c≤y.length := by have := Finset.mem_range.mp cr;omega
  obtain ⟨gs,gp,_,all⟩:=ledger_at y pos c cy cz
  refine ⟨gs,gp,?_⟩
  have same : levelRead y c=demands y := by
    unfold levelRead demands departures
    congr 1
    ext t
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨tc,tz⟩
      have ty : t<y.length := by
        by_contra! no
        have eq : t=y.length := by omega
        rw [eq] at tz;omega
      refine ⟨ty,?_,tz⟩
      by_contra no
      have step:=nextH y t ty
      rw [tz,if_neg no] at step
      have :=pos (t+1) (by omega);omega
    · rintro ⟨ty,_,tz⟩
      have tm : t∈P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),tz⟩
      have tc:=Finset.le_max' P t tm
      exact ⟨by omega,tz⟩
  rw [all,same]
end RecamanWordInterface

namespace RecamanWordInterface
open RecamanProgram RecamanSharp

theorem no_internal_floor (y : List Bool) (pos : ∀ i≤y.length, 0≤atHeight y i)
    (i : Nat) (hi : i≤y.length) (floor : atHeight y i=0) : query (y.take i)=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨z,⟨p,eq⟩,e⟩:=(query_true _).mp yes
  have inside:=congrArg List.length eq
  simp only [List.length_append,List.length_take,Nat.min_eq_left hi] at inside
  have small : y.take p.length=p := by
    have cut:=congrArg (List.take p.length) eq
    have plen : p.length ≤ i := by omega
    simpa only [List.take_left,List.take_take,Nat.min_eq_left plen] using cut.symm
  have nonneg:=pos p.length (by omega)
  change 0≤(sig (y.take p.length)).1 at nonneg
  rw [small] at nonneg
  change (sig (y.take i)).1=0 at floor
  rw [←eq,append,e] at floor
  change (sig p).1+1=0 at floor
  omega

theorem true_count (x y : List Bool) (before : suffixNonnegative x)
    (pos : ∀ i≤y.length, 0≤atHeight y i) :
    score (x++[true]) y=score [] y+(positiveStock x∩demands y).card := by
  classical
  let T:=departures y true 0
  let A:=T.filter (fun i => (readAt y i).toNat∈positiveStock x)
  have values : A.image (fun i => (readAt y i).toNat)=positiveStock x∩demands y := by
    ext a
    constructor
    · intro h
      obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨floor,stock⟩:=Finset.mem_filter.mp im
      exact Finset.mem_inter.mpr ⟨stock,Finset.mem_image.mpr ⟨i,floor,rfl⟩⟩
    · intro h
      obtain ⟨am,tm⟩:=Finset.mem_inter.mp h
      obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp tm
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨im,am⟩,rfl⟩
  have ca : A.card=(positiveStock x∩demands y).card := by
    rw [←values,Finset.card_image_of_injOn]
    intro i hi j hj same
    exact read_injective y pos (floor_pair _ (Finset.mem_filter.mp hi).1).1.le
      (floor_pair _ (Finset.mem_filter.mp hj).1).1.le same
  have Asub : A⊆Finset.range y.length := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have ca' : (∑ i ∈ Finset.range y.length, if i∈A then 1 else 0)=A.card := by
    have eq : (Finset.range y.length).filter (·∈A)=A := by
      ext i
      exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Asub h,h⟩⟩
    simpa [Finset.inter_eq_right.mpr Asub]
  rw [score_cut _ _ before (fun i il => pos i il.le),←ca,←ca']
  unfold scoreWith score
  simp only [List.nil_append,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have il:=(Finset.mem_range.mp hi).le
  have eqneed : need (y.take i)=readAt y i := by simp [need,readAt,List.length_take,Nat.min_eq_left il]
  have good:=read_pos y pos i il
  have s : ((readAt y i).toNat∈positiveStock x) ↔ readAt y i∈stock x := by
    rw [stockNat,Int.toNat_of_nonneg good.le]
    simp [show 0<(readAt y i).toNat by omega]
  have ma : i∈A ↔ y[i]?.getD false=true ∧ atHeight y i=0 ∧ readAt y i∈stock x := by
    simp [A,T,departures,hi,s,and_assoc]
  have imp : importedFlag (stock x) (y.take i)=true ↔ atHeight y i=0 ∧ readAt y i∈stock x := by
    simp [importedFlag,eqneed,atHeight]
  by_cases fl : atHeight y i=0
  · have none:=no_internal_floor y pos i il fl
    cases b : y[i]?.getD false <;> by_cases marked : readAt y i∈stock x <;> simp [b,ma,imp,fl,none,marked]
  · have no : importedFlag (stock x) (y.take i)=false := Bool.eq_false_iff.mpr (fun h => fl ((imp.mp h).1))
    simp [no,ma,fl]
end RecamanWordInterface

namespace RecamanWordInterface
open RecamanFullImports RecamanSharp RecamanProgram

theorem stock_ledger (x : List Bool) (roof : ∀ i, path x i ≤ path x (Fin.last x.length)) :
    ∃ d : List Nat, (∀ g∈d, donorGap g) ∧ sums d=insert 0 (positiveStock x) ∧ d.length≤(roofDown x).card := by
  have final : (wordWalk x).h x.length=0 := by change (sig (x.take x.length)).1-(sig x).1=0;simp
  obtain ⟨d,good,shape⟩:=ledger (wordWalk x) x.length (le_refl _) final (roofAt roof)
  have zero : 0∉positiveStock x := by simp [stockNat]
  have eq : sums d=insert 0 (positiveStock x) := by
    ext v
    rw [shape,←reading_iff x roof v]
    by_cases z : v=0
    · subst v
      have am : (0:Int)∈stock x := (stock_iff _ _).mpr ⟨[],by simp,rfl,rfl⟩
      simp [am]
    · simp [z,stockNat,show 0<v by omega]
  have sz:=sums_card d (fun t ht => by have a:=good t ht;unfold donorGap at a;omega)
  rw [eq,Finset.card_insert_of_notMem zero] at sz
  have cap : (positiveStock x).card≤(roofDown x).card := Finset.card_image_le.trans (positive_card x roof)
  exact ⟨d,good,eq,by omega⟩

theorem endpoints (y : List Bool) (pos : ∀ i≤y.length, 0≤atHeight y i) (high : 0<atHeight y y.length) :
    ∃ l : List Nat, (∀ v∈l, v=3 ∨ v=8 ∨ 13≤v) ∧ sums (1::l)=insert 0 (demands y) ∧
      ∀ (x : List Bool), (∀ i, path x i ≤ path x (Fin.last x.length)) → ∀ (m D : Nat),
        (m+1)*2^(score [] y)≤2^D →
        (m+1)*2^(score [] y+(1::l).length)≤(total (1::l)+1)*2^D →
        (m+1)*2^(score (x++[true]) y)≤((roofDown x).card+1)*2^D := by
  obtain ⟨l,good,record⟩:=receiver_ledger y pos high
  refine ⟨l,good,record,?_⟩
  intro x roof m D empty full
  obtain ⟨d,dg,ds,cap⟩:=stock_ledger x roof
  let g:=1::l
  have gp : ∀ t∈g, primitive t := by
    intro t h
    rcases List.mem_cons.mp h with e|h
    · exact Or.inl e
    · exact Or.inr (good _ h)
  have cmp:=compare g d gp dg
  have same : common d g=positiveStock x∩demands y := by
    unfold common
    change (sums d∩sums (1::l)).erase 0=_
    rw [ds,record]
    ext a
    by_cases z : a=0
    · subst a;simp [stockNat]
    · simp [z]
  have lim:=common_card d g (fun t ht => by have p:=gp t ht;unfold primitive at p;omega)
  have cardD : (common d g).card≤d.length := by
    have vac:=common_card g d (fun t ht => by have p:=dg t ht;unfold donorGap at p;omega)
    simpa only [common,Finset.inter_comm] using vac
  have ready:=endpoint_test lim cardD cmp empty full
  rw [true_count x y (nonnegative_suffix _ roof) pos,←same]
  exact ready.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right cap _))
end RecamanWordInterface

theorem recaman_two_extreme_donors_suffice_for_permanent_ascent_budget (y : List Bool) (pos : ∀ i≤y.length, 0≤RecamanWordInterface.atHeight y i)
    (high : 0<RecamanWordInterface.atHeight y y.length) :
    ∃ l : List Nat, (∀ v∈l, v=3 ∨ v=8 ∨ 13≤v) ∧
      RecamanFullImports.sums (1::l)=insert 0 (RecamanWordInterface.demands y) ∧
      ∀ (x : List Bool), (∀ i, RecamanSharp.path x i ≤ RecamanSharp.path x (Fin.last x.length)) →
        ∀ (m D : Nat), (m+1)*2^(RecamanSharp.score [] y)≤2^D →
        (m+1)*2^(RecamanSharp.score [] y+(1::l).length)≤(RecamanFullImports.total (1::l)+1)*2^D →
        (m+1)*2^(RecamanSharp.score (x++[true]) y)≤((RecamanWordInterface.roofDown x).card+1)*2^D := by
  exact RecamanWordInterface.endpoints y pos high
