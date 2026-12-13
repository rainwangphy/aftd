import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanTwoExtremeDonorsSufficeForPermanentAscentBudget
import AFTD.Kb.Tcs.RecamanProgramAllSuffixWitnesses
import AFTD.Kb.Tcs.RecamanPermanentAscentFloorReadingSpacing
import AFTD.Kb.Tcs.RecamanSharpBlockLanguageScore
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.RecamanArbitrarySharpBlockConcatenation
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_permanent_ascent_budget_iff_two_extreme_donors

Topic: combinatorics   Node: 7311bca4768a

Provenance: original. Related work: OP-2872; arXiv:2612.03291v1 §§7, 9.2. AFTD floor readings and primitive excursion construction.

Take any finite Boolean word y of unit steps from zero, true for a rise and false for a descent, with every prefix height RecamanWordInterface.atHeight y i nonnegative for i ≤ y.length and final height RecamanWordInterface.atHeight y y.length strictly positive. Write score(p,y) for RecamanSharp.score p y, the number of rise positions in y with some signed-area witness in the word p followed by y. There exists a list l of natural numbers each equal to 3, equal to 8, or at least 13 such that RecamanFullImports.sums (1::l), the set of partial sums including zero, equals zero adjoined to the floor demand set RecamanWordInterface.demands y. Put F = length(1::l) and C = RecamanFullImports.total (1::l), pricing the initial 1 at one and gaps 3, 8 and at least 13 at three, two and one respectively. For any natural numbers m and D, the two tests are (m+1)·2^score([],y) ≤ 2^D and (m+1)·2^(score([],y)+F) ≤ (C+1)·2^D. The donor requirement is that for every finite Boolean word x whose heights RecamanSharp.path x i are all at most its final height RecamanSharp.path x (Fin.last x.length), (m+1)·2^score(x++[true],y) ≤ (n+1)·2^D where n is the cardinality of RecamanWordInterface.roofDown x, the descents of x from that final height. For this list l and all m,D, the donor requirement is equivalent to the conjunction of the two tests.
-/

namespace RecamanDonorRealization
open RecamanWordInterface RecamanFullImports RecamanProgram RecamanSharp

def shape (u : List Bool) (g : Nat) : Prop :=
  sig (false::u)=(0,-(g:Int)) ∧ ∀ i : Fin (false::u).length, i.val≠0 → atHeight (false::u) i.val < 0

instance (u : List Bool) (g : Nat) : Decidable (shape u g) := by unfold shape;infer_instance

theorem stretch (u : List Bool) (g : Nat) (ok : shape u g) : shape (false::true::u) (g+3) := by
  obtain ⟨val,below⟩:=ok
  have old:=append [false] u
  change sig (false::u)=_ at old
  rw [val] at old
  constructor
  · have new:=append [false,false,true] u
    change sig (false::false::true::u)=_ at new
    rw [new]
    apply Prod.ext
    · have d:=congrArg Prod.fst old
      change (0:Int)= -1+(sig u).1 at d
      change -1+(sig u).1=0
      omega
    · have a:=congrArg Prod.snd old
      change -(g:Int)=0+(sig u).2+(u.length:Int)*(-1) at a
      change -3+(sig u).2+(u.length:Int)*(-1)= -((g+3:Nat):Int)
      push_cast;omega
  · intro i hi
    by_cases small : i.val≤2
    · have z : i.val=1 ∨ i.val=2 := by omega
      rcases z with h|h
      · rw [h];exact (by decide : (-1:Int)<0)
      · rw [h];exact (by decide : (-2:Int)<0)
    · let j:=i.val-3
      have bound:=i.isLt
      simp only [List.length_cons] at bound
      have mem : j+1<(false::u).length := by dsimp only [j];simp only [List.length_cons];omega
      have prior:=below ⟨j+1,mem⟩ (by simp)
      have eq : i.val=j+3 := by dsimp only [j];omega
      rw [eq]
      change (sig ([false,false,true]++u.take j)).1<0
      change (sig ([false]++u.take j)).1<0 at prior
      rw [append] at prior ⊢
      exact prior

theorem large (g : Nat) (lower : 13≤g) : ∃ u : List Bool, shape u g := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    by_cases small : g≤15
    · interval_cases g
      · exact ⟨[false,true,false,true,false,true,false,true,true],by decide +kernel⟩
      · exact ⟨[false,false,true,false,true,true,true],by decide +kernel⟩
      · exact ⟨[false,true,false,true,false,false,true,true,true],by decide +kernel⟩
    · obtain ⟨u,good⟩:=ih (g-3) (by omega) (by omega)
      have eq : g-3+3=g := by omega
      exact ⟨false::true::u,eq ▸ stretch u (g-3) good⟩

def block (w : List Bool) (g cost : Nat) : Prop :=
  sig w=(0,-(g:Int)) ∧ (∀ i≤w.length, atHeight w i≤0) ∧ (departures w false 0).card≤cost

theorem of_shape (u : List Bool) (g : Nat) (ok : shape u g) : block (false::u) g 1 := by
  obtain ⟨val,inter⟩:=ok
  refine ⟨val,?_,?_⟩
  · intro i hi
    by_cases eq : i=(false::u).length
    · rw [eq];simp [atHeight,val]
    by_cases zero : i=0
    · rw [zero];rfl
    exact (inter ⟨i,by omega⟩ zero).le
  · have sub : departures (false::u) false 0⊆{0} := by
      intro i mem
      obtain ⟨ir,_,floor⟩:=Finset.mem_filter.mp mem
      apply Finset.mem_singleton.mpr
      by_contra nz
      have lt : atHeight (false::u) i<0 := inter ⟨i,Finset.mem_range.mp ir⟩ nz
      rw [floor] at lt
      contradiction
    exact (Finset.card_le_card sub).trans_eq (Finset.card_singleton _)

theorem dep_join (w v : List Bool) (h : Int) (zero : (sig w).1=0) :
    (departures (w++v) false h).card=(departures w false h).card+(departures v false h).card := by
  simp only [departures,Finset.card_filter,List.length_append,Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have il:=Finset.mem_range.mp hi
    simp only [List.getElem?_append_left il,atHeight,List.take_append_of_le_length il.le] <;> rfl
  · apply Finset.sum_congr rfl
    intro i _
    simp [List.getElem?_append_right (Nat.le_add_right w.length i),atHeight,List.take_length_add_append,append,zero] <;> rfl

theorem join {w v : List Bool} {g h a b : Nat} (p : block w g a) (q : block v h b) : block (w++v) (g+h) (a+b) := by
  obtain ⟨wv,wp,wc⟩:=p
  obtain ⟨vv,vp,vc⟩:=q
  have z : (sig w).1=0 := by rw [wv]
  refine ⟨by rw [append,wv,vv];push_cast;congr 1 <;> ring,?_,?_⟩
  · intro i il
    by_cases small : i≤w.length
    · simpa only [atHeight,List.take_append_of_le_length small] using wp i small
    let j:=i-w.length
    have eq : i=w.length+j := by dsimp [j];omega
    have jv : j≤v.length := by rw [List.length_append] at il;omega
    rw [eq];simp only [atHeight,List.take_length_add_append,append,z,zero_add]
    exact vp j jv
  · rw [dep_join _ _ _ z];omega

theorem primitive_block (g : Nat) (p : primitive g) : ∃ w : List Bool, block w g (fee g) := by
  have one := of_shape [true] 1 (by decide)
  have four := of_shape [false,true,true] 4 (by decide)
  rcases p with e|e|e|lo
  · subst g;exact ⟨_,one⟩
  · subst g;exact ⟨_,join (join one one) one⟩
  · subst g;exact ⟨_,join four four⟩
  · obtain ⟨u,h⟩:=large g lo
    have price : fee g=1 := by unfold fee;split_ifs <;> omega
    exact ⟨_,price ▸ of_shape u g h⟩
end RecamanDonorRealization

namespace RecamanDonorRealization
open RecamanWordInterface RecamanFullImports RecamanProgram RecamanSharp

theorem zero_stock (w : List Bool) : (0:Int)∈stock w :=
  (stock_iff _ _).mpr ⟨[],by simp,rfl,rfl⟩

theorem shift_stock {w v : List Bool} {g a : Nat} {t : Int}
    (ok : block v g a) (mem : t∈stock w) : (g:Int)+t∈stock (w++v) := by
  obtain ⟨z,⟨p,eq⟩,zh,za⟩:=(stock_iff _ _).mp mem
  obtain ⟨sz,_,_⟩:=ok
  refine (stock_iff _ _).mpr ⟨z++v,⟨p,by rw [←List.append_assoc,eq]⟩,?_,?_⟩
  · simp [append,sz,zh]
  · simp [append,sz,zh];omega

theorem cover (l : List Nat) (gp : ∀ t∈l, primitive t) :
    ∃ w : List Bool, block w l.sum (total l) ∧ ∀ a∈sums l, (a:Int)∈stock w := by
  induction l with
  | nil =>
    refine ⟨[],⟨rfl,?_,?_⟩,?_⟩
    · intro i h;have e : i=0 := by simpa using h
      rw [e];rfl
    · decide
    · intro a m
      have eq : a=0 := Finset.mem_singleton.mp m
      subst a;exact zero_stock _
  | cons g l ih =>
    obtain ⟨w,wi,all⟩:=ih (fun a am => gp a (by simp [am]))
    obtain ⟨v,vi⟩:=primitive_block g (gp g (by simp))
    refine ⟨w++v,?_,?_⟩
    · change block (w++v) (g+l.sum) (fee g+total l)
      simpa only [Nat.add_comm] using join wi vi
    · intro a am
      rcases Finset.mem_insert.mp am with eq|post
      · subst a;exact zero_stock _
      · obtain ⟨b,bm,rfl⟩:=Finset.mem_image.mp post
        simpa only [Nat.cast_add] using shift_stock vi (all b bm)

theorem roof_bound {w : List Bool} {g c : Nat} (ok : block w g c) :
    (∀ i, path w i≤path w (Fin.last w.length)) ∧ (roofDown w).card≤c := by
  classical
  obtain ⟨val,wp,sz⟩:=ok
  have top : path w (Fin.last w.length)=0 := by simp [path,val]
  constructor
  · intro i
    rw [top];exact wp i.val (by have :=i.isLt;omega)
  · have e : (roofDown w).card=(departures w false 0).card := by
      unfold roofDown finite_walk_down_steps departures
      rw [top,Finset.filter_filter,Finset.card_filter,Finset.card_filter,←Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro t _
      have iff : (path w t.succ=path w t.castSucc-1 ∧ path w t.castSucc=0) ↔
          (w[t.val]?.getD false=false ∧ atHeight w t.val=0) := and_congr (step_direction w t).2 Iff.rfl
      by_cases ok : path w t.succ=path w t.castSucc-1 ∧ path w t.castSucc=0
      · rw [if_pos ok,if_pos (iff.mp ok)]
      · rw [if_neg ok,if_neg (fun h => ok (iff.mpr h))]
    omega

theorem extremes_iff (y : List Bool) (pos : ∀ i≤y.length, 0≤atHeight y i) (high : 0<atHeight y y.length) :
    ∃ l : List Nat, (∀ v∈l, v=3 ∨ v=8 ∨ 13≤v) ∧ sums (1::l)=insert 0 (demands y) ∧
      ∀ m D : Nat,
        (∀ x : List Bool, (∀ i, path x i≤path x (Fin.last x.length)) →
          (m+1)*2^(score (x++[true]) y)≤((roofDown x).card+1)*2^D) ↔
        (m+1)*2^(score [] y)≤2^D ∧
        (m+1)*2^(score [] y+(1::l).length)≤(total (1::l)+1)*2^D := by
  obtain ⟨l,lp,record,suffices'⟩:=endpoints y pos high
  refine ⟨l,lp,record,?_⟩
  intro m D
  constructor
  · intro all
    constructor
    · have empty:=all [] (by intro i;simp [path])
      have sz : (roofDown []).card=0 := by simp [roofDown]
      have none : positiveStock []=∅ := by decide
      rw [true_count _ _ (nonnegative_suffix _ (by intro i;simp [path])) pos,none,sz] at empty
      simpa using empty
    · have good (t : Nat) (tm : t∈1::l) : primitive t := by
        rcases List.mem_cons.mp tm with a|b
        · exact Or.inl a
        · exact Or.inr (lp t b)
      obtain ⟨w,wi,cov⟩:=cover (1::l) good
      obtain ⟨ceiling,size⟩:=roof_bound wi
      have zero : 0∉demands y := by
        intro z
        obtain ⟨i,im,eq⟩:=Finset.mem_image.mp z
        have :=read_pos y pos i (floor_pair y im).1.le
        omega
      have included : demands y⊆positiveStock w := by
        intro t tm
        apply (stockNat _ _).mpr
        have z : t≠0 := by intro eq;exact zero (eq ▸ tm)
        exact ⟨by omega,cov t (by rw [record];exact Finset.mem_insert_of_mem tm)⟩
      have card:=sums_card (1::l) (fun t tm => by have :=good t tm;unfold primitive at this;omega)
      rw [record,Finset.card_insert_of_notMem zero] at card
      have eq : (demands y).card=(1::l).length := by omega
      have test:=all w ceiling
      rw [true_count w y (nonnegative_suffix _ ceiling) pos,Finset.inter_eq_right.mpr included,eq] at test
      exact test.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right size _))
  · intro tests x roof
    exact suffices' x roof m D tests.1 tests.2
end RecamanDonorRealization

theorem recaman_permanent_ascent_budget_iff_two_extreme_donors (y : List Bool) (pos : ∀ i≤y.length, 0≤RecamanWordInterface.atHeight y i)
    (high : 0<RecamanWordInterface.atHeight y y.length) :
    ∃ l : List Nat, (∀ v∈l, v=3 ∨ v=8 ∨ 13≤v) ∧
      RecamanFullImports.sums (1::l)=insert 0 (RecamanWordInterface.demands y) ∧
      ∀ m D : Nat,
        (∀ x : List Bool, (∀ i, RecamanSharp.path x i≤RecamanSharp.path x (Fin.last x.length)) →
          (m+1)*2^(RecamanSharp.score (x++[true]) y)≤((RecamanWordInterface.roofDown x).card+1)*2^D) ↔
        (m+1)*2^(RecamanSharp.score [] y)≤2^D ∧
        (m+1)*2^(RecamanSharp.score [] y+(1::l).length)≤(RecamanFullImports.total (1::l)+1)*2^D := by
  exact RecamanDonorRealization.extremes_iff y pos high
