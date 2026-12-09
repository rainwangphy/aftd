import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.IntSquareSymmetry
import AFTD.Kb.NumberTheory.DavenportBoxExtremalSequence
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.DavenportConstantIntBoxTwoGe
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdTwo
import AFTD.Kb.NumberTheory.SubmultisetLiftsThroughMap
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.NumberTheory.DavenportConstant
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# radius_two_square_maximum_and_five_site_gap

Topic: elementary_number_theory   Node: c2dd5b1661f5

Provenance: original. Related work: AFTD research on arXiv:2610.16562, Theorem 1 and Conjecture 1; the paper explicitly enumerates the radius-two three-site case in Section 3.

The Davenport constant of the integer square [-2,2]² is 13. Every nonempty minimal zero-sum multiset of cardinality 13 in that square is, up to a square symmetry, five copies of (2,2), two copies of (−2,1) and six copies of (−1,−2). Every nonempty minimal zero-sum multiset in that square having exactly five distinct vectors has cardinality at most 10.
-/

open Multiset

set_option maxHeartbeats 7000000

set_option maxRecDepth 24000

namespace AftdSquareRadiusTwoCertificate

abbrev Pt := ℤ×ℤ
def grid : List Pt :=
  [-2,-1,0,1,2].flatMap (fun x : ℤ => ([-2,-1,0,1,2] : List ℤ).map (fun y => (x,y)))
def raw : Multiset Pt := replicate 5 (2,2)+replicate 2 (-2,1)+replicate 6 (-1,-2)
def templates : List (Multiset Pt) :=
  ([1,-1] : List ℤˣ).flatMap (fun e => ([1,-1] : List ℤˣ).flatMap (fun f =>
    [false,true].map (fun sw => raw.map (int_square_symmetry e f sw))))
def good (S : Multiset Pt) : Prop := (S.card < 13 ∧ (S.toFinset.card=5 → S.card ≤ 10)) ∨ S∈templates
instance (S : Multiset Pt) : Decidable (good S) := by unfold good;infer_instance
def key (p : Pt) : ℤ := 5*p.1+p.2
def enc (p : Pt) : ℤ := p.1+64*p.2
def dot (p q : Pt) : ℤ := p.1*q.1+p.2*q.2
def low (b : ℤ) (p : Pt) := b+min 0 (enc p)
def extend (bits : ℕ) (p : Pt) := bits ||| (bits <<< (enc p).natAbs)
def hit (b : ℤ) (bits : ℕ) (t : ℤ) : Bool := decide (b ≤ t) && bits.testBit (t-b).toNat
def allowed (q p : Pt) (v : List Pt) := v.filter (fun t => decide (0 ≤ dot q t ∨ key p ≤ key t))
def scan : ℕ → Multiset Pt → Pt → List Pt → ℤ → ℕ → Bool
  | 0,_,_,_,_,_ => false
  | fuel+1,U,q,v,b,bits => v.all fun p =>
    if 0 ≤ dot q p then true
    else if q+p=0 then decide (good (p ::ₘ U))
    else if hit b bits (-enc p) then true
    else scan fuel (p ::ₘ U) (q+p) (allowed q p v) (low b p) (extend bits p)

def seed (p : Pt) : Bool :=
  if p=0 then true else
    scan 12 {p} p (grid.filter (fun t => decide (key p ≤ key t))) (low 0 p) (extend 1 p)

def row (x : ℤ) := ([-2,-1,0,1,2] : List ℤ).all (fun y => seed (x,y))

theorem check_2 : row 2=true := by decide +kernel

theorem check_1 : row 1=true := by decide +kernel

theorem check_0 : row 0=true := by decide +kernel

theorem check_m1 : row (-1)=true := by decide +kernel

theorem check_m2 : row (-2)=true := by decide +kernel

theorem radius_two_prefix_computations : ∀ p∈grid,seed p=true := by
  intro p hp
  obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
  have r : row x=true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact check_m2
    · exact check_m1
    · exact check_0
    · exact check_1
    · exact check_2
  exact List.all_eq_true.mp r y hy

private def Sound (U : Multiset Pt) (b : ℤ) (bits : ℕ) : Prop :=
  ∀ j : ℕ,bits.testBit j=true → ∃ V ≤ U,enc V.sum=b+j

private theorem empty_sound : Sound 0 0 1 := by
  intro j h
  have e : j=0 := by
    cases j with
    | zero => rfl
    | succ t => simp [Nat.testBit_add_one] at h
  subst j;exact ⟨0,le_rfl,by decide⟩

private theorem update_sound (U : Multiset Pt) (p : Pt) (b : ℤ) (bits : ℕ)
    (base : Sound U b bits) : Sound (p ::ₘ U) (low b p) (extend bits p) := by
  intro j h
  simp only [extend,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at h
  have add (x y : Pt) : enc (x+y)=enc x+enc y := by dsimp [enc];ring
  have use0 (i : ℕ) (ii : bits.testBit i=true) :
      ∃ V ≤ p ::ₘ U,enc V.sum=b+i := by
    obtain ⟨V,v,h⟩:=base i ii
    exact ⟨V,v.trans (le_cons_self ..),h⟩
  have use1 (i : ℕ) (ii : bits.testBit i=true) :
      ∃ V ≤ p ::ₘ U,enc V.sum=b+i+enc p := by
    obtain ⟨V,v,h⟩:=base i ii
    exact ⟨p ::ₘ V,cons_le_cons _ v,by rw [sum_cons,add,h];ring⟩
  have ea:=Int.natCast_natAbs (enc p)
  by_cases nonneg : 0 ≤ enc p
  · rw [abs_of_nonneg nonneg] at ea
    rw [low,min_eq_left nonneg,add_zero]
    rcases h with old|⟨room,earlier⟩
    · exact use0 j old
    · obtain ⟨V,v,e⟩:=use1 _ earlier
      exact ⟨V,v,by omega⟩
  · have n : enc p ≤ 0 := by omega
    rw [abs_of_nonpos n] at ea
    rw [low,min_eq_right n]
    rcases h with old|⟨room,earlier⟩
    · obtain ⟨V,v,e⟩:=use1 j old
      exact ⟨V,v,by omega⟩
    · obtain ⟨V,v,e⟩:=use0 _ earlier
      exact ⟨V,v,by omega⟩

private theorem sum_small (V : Multiset Pt) (box : ∀ z∈V,-2 ≤ z.1 ∧ z.1 ≤ 2) :
    -2*(V.card:ℤ) ≤ V.sum.1 ∧ V.sum.1 ≤ 2*(V.card:ℤ) := by
  induction V using Multiset.induction_on with
  | empty => simp
  | cons p V ih =>
    have t:=ih (fun z hz => box z (mem_cons_of_mem hz))
    have u:=box p (mem_cons_self ..)
    simp only [card_cons,Nat.cast_add,Nat.cast_one,sum_cons,Prod.fst_add]
    omega

private theorem choose_negative (R : Multiset Pt) (q : Pt) (nq : q≠0) (tot : q+R.sum=0) :
    ∃ p∈R,dot q p < 0 := by
  by_contra! h
  have total (T : Multiset Pt) (sub : T ≤ R) : 0 ≤ dot q T.sum := by
    induction T using Multiset.induction_on with
    | empty => simp [dot]
    | cons p T ih =>
      have a:=h p (mem_of_le sub (mem_cons_self ..))
      have b:=ih ((le_cons_self ..).trans sub)
      rw [sum_cons];dsimp [dot] at a b ⊢;linarith
  have a:=total R le_rfl
  have x : q.1+R.sum.1=0 := congrArg Prod.fst tot
  have y : q.2+R.sum.2=0 := congrArg Prod.snd tot
  have sx : 0 ≤ q.1^2 := sq_nonneg _
  have sy : 0 ≤ q.2^2 := sq_nonneg _
  have eq : q.1^2+q.2^2=0 := by dsimp [dot] at a;nlinarith only [a,sx,sy,congrArg (q.1*·) x,congrArg (q.2*·) y]
  exact nq (Prod.ext (by change q.1=0;nlinarith) (by change q.2=0;nlinarith))

private theorem scan_sound (fuel : ℕ) (S : Multiset Pt) (atom : multiset_is_minimal_zero_sum S)
    (box : ∀ z∈S,-2 ≤ z.1 ∧ z.1 ≤ 2) :
    ∀ (U R : Multiset Pt) (q : Pt) (v : List Pt) (b : ℤ) (bits : ℕ),
      U+R=S → U.sum=q → q≠0 → U.card+fuel ≤ 13 → (∀ z∈R,z∈v) → Sound U b bits →
      scan fuel U q v b bits=true → good S := by
  classical
  induction fuel with
  | zero => intros;contradiction
  | succ fuel ih =>
    intro U R q v b bits part sq nq size admissible bs cert
    have tot : q+R.sum=0 := by rw [←sq,←sum_add,part,atom.2.1]
    obtain ⟨t,ht,td⟩:=choose_negative R q nq tot
    let neg:=R.toFinset.filter (fun z => dot q z < 0)
    obtain ⟨p,hp,least⟩:=Finset.exists_min_image neg key
      ⟨t,Finset.mem_filter.mpr ⟨mem_toFinset.mpr ht,td⟩⟩
    obtain ⟨pr,pn⟩:=Finset.mem_filter.mp hp
    have mem : p∈R := mem_toFinset.mp pr
    have pv:=admissible p mem
    obtain ⟨R',rr⟩:=exists_cons_of_mem mem
    have parts : (p ::ₘ U)+R'=S := by rw [←part,rr];simp [add_comm]
    have pu : p ::ₘ U ≤ S := parts ▸ le_add_right _ _
    have rem (z) (hz : z∈R') : z∈R := rr ▸ mem_cons_of_mem hz
    have next (z) (hz : z∈R') : z∈allowed q p v := by
      apply List.mem_filter.mpr
      refine ⟨admissible z (rem z hz),decide_eq_true ?_⟩
      by_cases nz : 0 ≤ dot q z
      · exact Or.inl nz
      · exact Or.inr (least z (Finset.mem_filter.mpr ⟨mem_toFinset.mpr (rem z hz),by omega⟩))
    have cb:=List.all_eq_true.mp cert p pv
    simp only [if_neg (not_le_of_gt pn)] at cb
    by_cases finish : q+p=0
    · rw [if_pos finish] at cb
      have done:=atom.2.2 _ pu (by simp) (by rw [sum_cons,sq,add_comm,finish])
      exact done ▸ (of_decide_eq_true cb)
    rw [if_neg finish] at cb
    by_cases visited : hit b bits (-enc p)=true
    · have vc : decide (b ≤ -enc p) = true ∧ bits.testBit (-enc p-b).toNat = true := by simpa only [hit,Bool.and_eq_true] using visited
      have bl : b ≤ -enc p := of_decide_eq_true vc.1
      obtain ⟨V,vu,vs⟩:=bs _ vc.2
      have ev:=Int.toNat_of_nonneg (show 0 ≤ -enc p-b by omega)
      have eq : enc V.sum+enc p=0 := by omega
      have bound:=sum_small V (fun z hz => box z (mem_of_le (vu.trans ((le_cons_self ..).trans pu)) hz))
      have vcard:=card_le_card vu
      have bb:=box p (mem_of_le pu (mem_cons_self ..))
      dsimp [enc] at eq
      have zs : (p ::ₘ V).sum=0 := by
        rw [sum_cons];apply Prod.ext <;> change _+_=0 <;> omega
      have done:=atom.2.2 _ ((cons_le_cons p vu).trans pu) (by simp) zs
      have high : S ≤ p ::ₘ U := done ▸ cons_le_cons p vu
      have same:=le_antisymm pu high
      exact False.elim (finish (by rw [←sq,add_comm,←sum_cons,same,atom.2.1]))
    · rw [if_neg visited] at cb
      exact ih (p ::ₘ U) R' (q+p) (allowed q p v) (low b p) (extend bits p)
        parts (by simp [sq,add_comm]) finish (by simp only [card_cons];omega) next (update_sound U p b bits bs) cb

theorem radius_two_prefix_certificates_cover (checked : ∀ p∈grid,seed p=true) (S : Multiset Pt)
    (atom : multiset_is_minimal_zero_sum S) (box : ∀ p∈S,p∈int_box_two 2) : good S := by
  classical
  obtain ⟨t,ht⟩:=Multiset.exists_mem_of_ne_zero atom.1
  obtain ⟨p,mp,leastF⟩:=Finset.exists_min_image S.toFinset key ⟨t,mem_toFinset.mpr ht⟩
  have mem : p∈S:=mem_toFinset.mp mp
  have least (v) (hv : v∈S) := leastF v (mem_toFinset.mpr hv)
  have inside (z) (hz : z∈S) : -2 ≤ z.1 ∧ z.1 ≤ 2 ∧ -2 ≤ z.2 ∧ z.2 ≤ 2 := by
    have t:=box z hz
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at t
    exact ⟨t.1.1,t.1.2,t.2⟩
  have g (z) (hz : z∈S) : z∈grid := by
    obtain ⟨x,y⟩:=z;obtain ⟨a,b,c,d⟩:=inside (x,y) hz
    change -2 ≤ x at a;change x ≤ 2 at b;change -2 ≤ y at c;change y ≤ 2 at d
    interval_cases x <;> interval_cases y <;> decide
  by_cases z : p=0
  · subst p
    have eq:=atom.2.2 {0} (singleton_le.mpr mem) (by simp) (by simp)
    exact Or.inl (by rw [←eq];decide)
  obtain ⟨R,part⟩:=exists_cons_of_mem mem
  have cert:=checked p (g p mem)
  rw [seed,if_neg z] at cert
  apply scan_sound 12 S atom (fun t ht => ⟨(inside t ht).1,(inside t ht).2.1⟩) {p} R p _ _ _
    (by simpa using part.symm) (by simp) z (by simp) _ _ cert
  · intro t ht
    have tm : t∈S := part ▸ mem_cons_of_mem ht
    exact List.mem_filter.mpr ⟨g t tm,decide_eq_true (least t tm)⟩
  · exact update_sound 0 p 0 1 empty_sound

end AftdSquareRadiusTwoCertificate

open AftdSquareRadiusTwoCertificate

private theorem davenport_radius_two_square_exact_and_extremal :
    davenport_constant (↑(int_box_two 2) : Set (ℤ×ℤ))=13 ∧
    ∀ S : Multiset (ℤ×ℤ),(∀ p∈S,p∈int_box_two 2) → multiset_is_minimal_zero_sum S → S.card=13 →
      ∃ e f : ℤˣ,∃ sw : Bool,S=(davenport_box_extremal_sequence 2).map (int_square_symmetry e f sw) := by
  classical
  have rawEq : raw=davenport_box_extremal_sequence 2 := by
    simp only [davenport_box_extremal_sequence,nat_least_prime_not_dvd_two]
    rfl
  have all (S : Multiset (ℤ×ℤ)) (box : ∀ p∈S,p∈int_box_two 2) (min : multiset_is_minimal_zero_sum S) :
      S.card < 13 ∨ ∃ e f : ℤˣ,∃ sw : Bool,S=raw.map (int_square_symmetry e f sw) := by
    rcases radius_two_prefix_certificates_cover radius_two_prefix_computations S min box with low|hit
    · exact Or.inl low.1
    obtain ⟨e,_,t⟩:=List.mem_flatMap.mp hit
    obtain ⟨f,_,t⟩:=List.mem_flatMap.mp t
    obtain ⟨sw,_,eq⟩:=List.mem_map.mp t
    exact Or.inr ⟨e,f,sw,eq.symm⟩
  constructor
  · apply le_antisymm
    · apply sSup_le
      rintro n ⟨S,box,atom,rfl⟩
      have h : S.card ≤ 13 := by
        rcases all S box atom with h|⟨e,f,sw,rfl⟩
        · omega
        · rw [card_map];decide
      exact_mod_cast h
    · have lo:=davenport_constant_int_box_two_ge 2 (by decide)
      simpa [nat_least_prime_not_dvd_two] using lo
  · intro S box atom eq
    rcases all S box atom with low|⟨e,f,sw,h⟩
    · omega
    · exact ⟨e,f,sw,rawEq ▸ h⟩


private theorem radius_two_five_site_square_atoms_have_length_at_most_ten
    (S : Multiset (ℤ×ℤ)) (box : ∀ p∈S,p∈int_box_two 2) (atom : multiset_is_minimal_zero_sum S)
    (five : S.toFinset.card=5) : S.card ≤ 10 := by
  rcases radius_two_prefix_certificates_cover radius_two_prefix_computations S atom box with h|hit
  · exact h.2 five
  · have t : ∀ T∈templates,T.toFinset.card=3 := by decide +kernel
    have z:=t S hit;omega

theorem radius_two_square_maximum_and_five_site_gap :
    davenport_constant (↑(int_box_two 2) : Set (ℤ×ℤ))=13 ∧
    (∀ S : Multiset (ℤ×ℤ),(∀ p∈S,p∈int_box_two 2) → multiset_is_minimal_zero_sum S → S.card=13 →
      ∃ e f : ℤˣ,∃ sw : Bool,S=(davenport_box_extremal_sequence 2).map (int_square_symmetry e f sw)) ∧
    (∀ S : Multiset (ℤ×ℤ),(∀ p∈S,p∈int_box_two 2) → multiset_is_minimal_zero_sum S →
      S.toFinset.card=5 → S.card ≤ 10) := by
  exact ⟨davenport_radius_two_square_exact_and_extremal.1,davenport_radius_two_square_exact_and_extremal.2,radius_two_five_site_square_atoms_have_length_at_most_ten⟩
