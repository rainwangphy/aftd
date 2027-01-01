import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSqrtConcentration
import AFTD.Kb.Tcs.UlamSubexponentialBound
import AFTD.Kb.Tcs.UlamTransitiveGrowth
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamCommonOrderCore

/-!
# ulam_fixed_core

Topic: combinatorics   Node: b31ef72540e3

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Consequences for arbitrary relabeling groups of large Ulam anticodes. Derived from ulam_sqrt_concentration using the order of a half-orbit as in the transitive argument. Motivated by experiments 97562, 97677 and 97974.

Let t=n−d≤2^r and suppose |F|≥n!/t!, h>0, h²≥2592(d+h), 2^h≥d+h+1. There is a fixed set W of exactly t letters on which every row is within Ulam distance h+hr of one reference row. At least t−7h−12hr letters in W are fixed individually by every relabeling preserving the family.
-/

namespace URigid
open UBound Finset
variable {n : ℕ}

lemma cut (a : Word n) (B : Pool n) :
    ∃ A ⊆ B, B.card ≤ 2*A.card ∧ 2*A.card ≤ B.card+1 ∧
      ∀ g : Word n, ∀ R : Pool n, R ⊆ B → R ⊆ B.image g → Same a (a.trans g) R →
        R.card + A.card ≤ B.card + (A ∩ A.image g).card := by
  let k := (B.card+1)/2
  let r := rk a B
  have inj : Set.InjOn r ↑B := by
    intro x hx y hy e
    rcases lt_trichotomy (pos a x) (pos a y) with lt|eq|gt
    · exact (((rk_lt hx hy).mpr lt).ne e).elim
    · exact pos_inj a eq
    · exact (((rk_lt hy hx).mpr gt).ne e.symm).elim
  have ranks : B.image r = range B.card := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      apply mem_range.mpr
      change (B.filter fun y => pos a y < pos a x).card < B.card
      apply card_lt_card
      exact ⟨filter_subset _ _,fun back => (lt_irrefl _) (mem_filter.mp (back hx)).2⟩
    · rw [card_image_of_injOn inj,card_range]
  let A := B.filter fun x => r x < k
  have ab : A ⊆ B := filter_subset _ _
  have init : A.image r = range k := by
    ext j
    constructor
    · intro hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (mem_filter.mp hx).2
    intro hj
    have jk := mem_range.mp hj
    have jm : j ∈ B.image r := by
      rw [ranks]
      exact mem_range.mpr (by omega)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp jm
    exact mem_image_of_mem r (mem_filter.mpr ⟨hx,jk⟩)
  have ia : Set.InjOn r ↑A := fun _ hx _ hy e => inj (ab hx) (ab hy) e
  have size : A.card = k := by
    rw [← card_image_of_injOn ia,init,card_range]
  have early {x y : Fin n} (hx : x ∈ A) (hy : y ∈ B) (out : y ∉ A) :
      pos a x < pos a y := by
    have ge : k ≤ r y := le_of_not_gt fun lt => out (mem_filter.mpr ⟨hy,lt⟩)
    exact (rk_lt (ab hx) hy).mp (lt_of_lt_of_le (mem_filter.mp hx).2 ge)
  refine ⟨A,ab,by omega,by omega,?_⟩
  intro g R rb rg same
  have pull (L : Pool n) (x : Fin n) : x ∈ L.image g ↔ g.symm x ∈ L := by
    constructor
    · intro hm
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
      rwa [g.symm_apply_apply]
    · intro hx
      exact mem_image.mpr ⟨g.symm x,hx,g.apply_symm_apply x⟩
  by_cases left : R ∩ A ⊆ A ∩ A.image g
  · rw [← card_union_add_card_inter R A]
    exact Nat.add_le_add (card_le_card (union_subset rb ab)) (card_le_card left)
  have right : R ∩ A.image g ⊆ A ∩ A.image g := by
    obtain ⟨x,hx,out⟩ := not_subset.mp left
    obtain ⟨xr,xa⟩ := mem_inter.mp hx
    have xg : g.symm x ∉ A := fun e =>
      out (mem_inter.mpr ⟨xa,(pull A x).mpr e⟩)
    intro y hy
    obtain ⟨yr,yg⟩ := mem_inter.mp hy
    refine mem_inter.mpr ⟨?_,yg⟩
    by_contra ya
    have xy := (same x xr y yr).mp (early xa (rb yr) ya)
    have yx := early ((pull A y).mp yg) ((pull B x).mp (rg xr)) xg
    exact yx.asymm xy
  have sub : A.image g ⊆ B.image g := by
    intro x hx
    exact (pull B x).mpr (ab ((pull A x).mp hx))
  have le := Nat.add_le_add (card_le_card (union_subset rg sub)) (card_le_card right)
  rw [card_union_add_card_inter,card_image_of_injective _ g.injective,
    card_image_of_injective B g.injective] at le
  exact le

end URigid

namespace URigid
open UBound Finset

variable {n : ℕ}

lemma orbits (H : Fam n) (V : Pool n) (D : Word n → Pool n)
    (closed : ∀ g ∈ H, ∀ f ∈ H, g.trans f ∈ H)
    (back : ∀ g ∈ H, g.symm ∈ H)
    (iden : Equiv.refl (Fin n) ∈ H)
    (each : ∀ O : Pool n, 2 ≤ O.card →
      (∀ g ∈ H, ∀ x ∈ O, g x ∈ O) →
      (∀ x ∈ O, ∀ y ∈ O, ∃ g ∈ H, g x = y) →
      H.card * (V ∩ O).card ≤ 6 * ∑ g ∈ H, ((V \ D g) ∩ O).card)
    (Q : Pool n)
    (inv : ∀ g ∈ H, ∀ x ∈ Q, g x ∈ Q)
    (move : ∀ x ∈ Q, ∃ g ∈ H, g x ≠ x) :
    H.card * (V ∩ Q).card ≤ 6 * ∑ g ∈ H, ((V \ D g) ∩ Q).card := by
  revert inv move
  refine Finset.strongInductionOn Q ?_
  intro R ih hR hm
  rcases R.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp [he]
  let O : Pool n := H.image (fun g => g x)
  have hxO : x ∈ O := mem_image.mpr ⟨Equiv.refl (Fin n), iden, rfl⟩
  have sub : O ⊆ R := by
    intro y hy
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hy
    exact hR g hg x hx
  have hO : ∀ g ∈ H, ∀ y ∈ O, g y ∈ O := by
    intro g hg y hy
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨f.trans g, closed f hf g hg, rfl⟩
  have tr : ∀ y ∈ O, ∀ z ∈ O, ∃ g ∈ H, g y = z := by
    intro y hy z hz
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hy
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hz
    refine ⟨f.symm.trans g, closed _ (back f hf) g hg, ?_⟩
    exact congrArg g (f.symm_apply_apply x)
  have sz : 2 ≤ O.card := by
    obtain ⟨g, hg, ne⟩ := hm x hx
    exact one_lt_card.mpr ⟨x, hxO, g x, mem_image.mpr ⟨g, hg, rfl⟩, Ne.symm ne⟩
  have lt : R \ O ⊂ R := by
    refine ⟨sdiff_subset, ?_⟩
    intro h
    exact (mem_sdiff.mp (h hx)).2 hxO
  have rest : ∀ g ∈ H, ∀ y ∈ R \ O, g y ∈ R \ O := by
    intro g hg y hy
    obtain ⟨hyR, hyO⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨hR g hg y hyR, fun h => hyO ?_⟩
    simpa using hO _ (back g hg) _ h
  have small := ih (R \ O) lt rest (fun y hy => hm y (mem_sdiff.mp hy).1)
  have splitCard (A : Pool n) :
      (A ∩ R).card = (A ∩ O).card + (A ∩ (R \ O)).card := by
    have eq : A ∩ R = (A ∩ O) ∪ (A ∩ (R \ O)) := by
      ext y
      simp only [mem_inter, mem_union, mem_sdiff]
      by_cases h : y ∈ O
      · simp [h, sub h]
      · simp [h]
    have dis : Disjoint (A ∩ O) (A ∩ (R \ O)) := by
      refine disjoint_left.mpr ?_
      intro y hy hz
      exact (mem_sdiff.mp (mem_inter.mp hz).2).2 (mem_inter.mp hy).2
    rw [eq, card_union_of_disjoint dis]
  rw [splitCard V, Nat.mul_add]
  have sumEq :
      (∑ g ∈ H, ((V \ D g) ∩ R).card) =
        (∑ g ∈ H, ((V \ D g) ∩ O).card) +
        (∑ g ∈ H, ((V \ D g) ∩ (R \ O)).card) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun g _ => splitCard (V \ D g)
  rw [sumEq, Nat.mul_add]
  exact Nat.add_le_add (each O sz hO tr) small

end URigid

namespace URigid
open UBound Finset
variable {n : ℕ}

lemma average (H : Fam n) (O A : Pool n) (sub : A ⊆ O) (non : 2 ≤ O.card)
    (small : 3 * A.card ≤ 2 * O.card) (inv : ∀ g ∈ H, ∀ x ∈ O, g x ∈ O)
    (trans : ∀ x ∈ O, ∀ y ∈ O, ∃ g ∈ H, g x = y)
    (closed : ∀ g ∈ H, ∀ f ∈ H, g.trans f ∈ H) :
    3 * (∑ g ∈ H, (A ∩ A.image g).card) ≤ 2 * H.card * A.card := by
  classical
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < O.card by omega)
  let hits (x : Fin n) := H.filter fun g : Word n => x ∈ A.image g
  have one (x y : Fin n) (hx : x ∈ O) (hy : y ∈ O) :
      (hits x).card ≤ (hits y).card := by
    obtain ⟨ρ, hr, xy⟩ := trans x hx y hy
    apply card_le_card_of_injOn (fun g : Word n => g.trans ρ)
    · intro g hg
      obtain ⟨gh, gx⟩ := mem_filter.mp hg
      obtain ⟨i, hi, gi⟩ := mem_image.mp gx
      refine mem_filter.mpr ⟨closed g gh ρ hr, mem_image.mpr ⟨i, hi, ?_⟩⟩
      change ρ (g i) = y
      rw [gi, xy]
    intro g _ h _ eq
    apply Equiv.ext
    intro i
    exact ρ.injective (congrArg (fun k : Word n => k i) eq)
  let m := (hits z).card
  have inc (R : Pool n) (rs : R ⊆ O) :
      (∑ g ∈ H, (R ∩ A.image g).card) = R.card * m := by
    calc
      _ = ∑ g ∈ H, (R.filter fun x => x ∈ A.image g).card := by
        simp only [filter_mem_eq_inter]
      _ = ∑ x ∈ R, (hits x).card := by
        simp only [hits, card_filter]
        exact sum_comm
      _ = ∑ _x ∈ R, m := sum_congr rfl fun x hx =>
        le_antisymm (one x z (rs hx) hz) (one z x hz (rs hx))
      _ = _ := by simp
  have whole : O.card * m = H.card * A.card := by
    calc
      _ = ∑ g ∈ H, (O ∩ A.image g).card := (inc O Subset.rfl).symm
      _ = ∑ _g ∈ H, A.card := by
        refine sum_congr rfl fun g hg => ?_
        have inside : A.image g ⊆ O := image_subset_iff.mpr fun x hx => inv g hg x (sub hx)
        rw [inter_eq_right.mpr inside, card_image_of_injective _ g.injective]
      _ = _ := by simp
  calc
    _ = 3 * A.card * m := by rw [inc A sub, mul_assoc]
    _ ≤ 2 * O.card * m := Nat.mul_le_mul_right _ small
    _ = 2 * H.card * A.card := by rw [mul_assoc, whole, mul_assoc]

lemma each_orbit (H : Fam n) (a : Word n) (V : Pool n) (D : Word n → Pool n)
    (sub : ∀ g ∈ H, D g ⊆ V) (sub' : ∀ g ∈ H, D g ⊆ V.image g)
    (order : ∀ g ∈ H, Same a (a.trans g) (D g))
    (closed : ∀ g ∈ H, ∀ f ∈ H, g.trans f ∈ H)
    (back : ∀ g ∈ H, g.symm ∈ H)
    (O : Pool n) (non : 2 ≤ O.card)
    (inv : ∀ g ∈ H, ∀ x ∈ O, g x ∈ O)
    (trans : ∀ x ∈ O, ∀ y ∈ O, ∃ g ∈ H, g x = y) :
    H.card * (V ∩ O).card ≤ 6 * ∑ g ∈ H, ((V \ D g) ∩ O).card := by
  classical
  let B := V ∩ O
  obtain ⟨A,ab,lo,hi,pos⟩ := cut a B
  have bo : B ⊆ O := inter_subset_right
  have small : 3*A.card ≤ 2*O.card := by
    have := card_le_card bo
    omega
  have avg := average H O A (ab.trans bo) non small inv trans closed
  have one (g : Word n) (hg : g ∈ H) : A.card ≤
      ((V \ D g) ∩ O).card + (A ∩ A.image g).card := by
    have left : D g ∩ O ⊆ B := inter_subset_inter (sub g hg) Subset.rfl
    have right : D g ∩ O ⊆ B.image g := by
      intro x hx
      obtain ⟨i,iv,rfl⟩ := mem_image.mp (sub' g hg (mem_inter.mp hx).1)
      have inO := inv g.symm (back g hg) _ (mem_inter.mp hx).2
      rw [g.symm_apply_apply] at inO
      exact mem_image.mpr ⟨i,mem_inter.mpr ⟨iv,inO⟩,rfl⟩
    have loss := pos g _ left right ((order g hg).mono inter_subset_left)
    have diff : (V \ D g) ∩ O = B \ (D g ∩ O) := by
      ext x
      simp only [B,mem_inter,mem_sdiff]
      tauto
    rw [diff,card_sdiff_of_subset left]
    omega
  have total : H.card * A.card ≤
      (∑ g ∈ H, ((V \ D g) ∩ O).card) + ∑ g ∈ H, (A ∩ A.image g).card := by
    simpa only [sum_add_distrib,sum_const,smul_eq_mul] using
      (sum_le_sum one)
  have bound : H.card * (V ∩ O).card ≤ 2 * (H.card * A.card) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ lo
  rw [mul_assoc 2] at avg
  omega

end URigid
open UBound Finset

namespace URigid
open UBound Finset
variable {n : ℕ}

lemma rigid (F : Fam n) (V : Pool n) (a : Word n) (l : ℕ)
    (supply : ∀ g : Word n, (∀ p ∈ F, p.trans g ∈ F) →
      ∃ D ⊆ V, D ⊆ V.image g ∧ Same a (a.trans g) D ∧ (V \ D).card ≤ l) :
    ∃ X ⊆ V, V.card ≤ X.card + 6*l ∧
      ∀ g : Word n, (∀ p ∈ F, p.trans g ∈ F) → ∀ x ∈ X, g x = x := by
  classical
  let H := (univ : Fam n).filter fun g => ∀ p ∈ F, p.trans g ∈ F
  have iden : Equiv.refl (Fin n) ∈ H := mem_filter.mpr ⟨mem_univ _,fun p pf => pf⟩
  have back (g : Word n) (hg : g ∈ H) : g.symm ∈ H := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    let f : Word n → Word n := fun w => w.trans g
    have inj : Function.Injective f := by
      intro u v e
      exact Equiv.ext fun i => g.injective (congrArg (fun w : Word n => w i) e)
    have eq : F.image f = F := eq_of_subset_of_card_le
      (image_subset_iff.mpr (mem_filter.mp hg).2) (card_image_of_injective F inj).ge
    intro q qf
    obtain ⟨p,pf,rfl⟩ := mem_image.mp (show q ∈ F.image f by rw [eq]; exact qf)
    have ret : (f p).trans g.symm = p := Equiv.ext fun i => g.symm_apply_apply (p i)
    rwa [ret]
  have closed (g : Word n) (hg : g ∈ H) (f : Word n) (hf : f ∈ H) : g.trans f ∈ H :=
    mem_filter.mpr ⟨mem_univ _,fun p pf => (mem_filter.mp hf).2 _ ((mem_filter.mp hg).2 p pf)⟩
  have provide (g : Word n) : ∃ D : Pool n, g ∈ H →
      D ⊆ V ∧ D ⊆ V.image g ∧ Same a (a.trans g) D ∧ (V \ D).card ≤ l := by
    by_cases hg : g ∈ H
    · obtain ⟨D,dv,more⟩ := supply g (mem_filter.mp hg).2
      exact ⟨D,fun _ => ⟨dv,more⟩⟩
    exact ⟨∅,fun h => (hg h).elim⟩
  choose D prop using provide
  let Q := (univ : Pool n).filter fun x => ∃ g ∈ H, g x ≠ x
  have move (x : Fin n) (hx : x ∈ Q) : ∃ g ∈ H, g x ≠ x := (mem_filter.mp hx).2
  have inv (g : Word n) (hg : g ∈ H) (x : Fin n) (hx : x ∈ Q) : g x ∈ Q := by
    by_cases h : g x = x
    · rwa [h]
    exact mem_filter.mpr ⟨mem_univ _,g,hg,fun he => h (g.injective he)⟩
  have each := each_orbit H a V D (fun g hg => (prop g hg).1)
    (fun g hg => (prop g hg).2.1) (fun g hg => (prop g hg).2.2.1) closed back
  have bound : (V ∩ Q).card ≤ 6 * l := by
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (show H.Nonempty from ⟨_,iden⟩))
    calc
      _ ≤ 6 * ∑ g ∈ H, ((V \ D g) ∩ Q).card := orbits H V D closed back iden each Q inv move
      _ ≤ 6 * ∑ _g ∈ H, l := Nat.mul_le_mul_left _ (sum_le_sum fun g hg =>
        (card_le_card inter_subset_left).trans (prop g hg).2.2.2)
      _ = H.card * (6 * l) := by rw [sum_const,smul_eq_mul,mul_left_comm]
  refine ⟨V \ Q,sdiff_subset,?_,?_⟩
  · have := card_sdiff_add_card_inter V Q
    omega
  intro g keep x hx
  by_contra bad
  exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,g,mem_filter.mpr ⟨mem_univ _,keep⟩,bad⟩)

end URigid

open UBound Finset

theorem ulam_fixed_core {n d t h r : ℕ} (size : n = d+t)
    (F : Fam n) (ok : Anti F d) (big : n.factorial ≤ F.card * t.factorial)
    (cost : 2592*(d+h) ≤ h*h) (cheap : d+h+1 ≤ 2^h) (hp : 0 < h) (log : t ≤ 2^r) :
    ∃ W : Pool n, W.card = t ∧ ∃ a ∈ F, (∀ b ∈ F, UBound.dist a b W ≤ h + h*r) ∧
      ∃ X ⊆ W, t ≤ X.card + 7*h + 12*(h*r) ∧
      ∀ g : Word n, (∀ p ∈ F, p.trans g ∈ F) → ∀ x ∈ X, g x = x := by
  classical
  have ne : F.Nonempty := card_pos.mp
    (Nat.pos_of_mul_pos_right ((Nat.factorial_pos _).trans_le big))
  by_cases ht : t ≤ h
  · obtain ⟨W,_,wt⟩ := Finset.exists_subset_card_eq
      (show t ≤ (univ : Pool n).card by rw [card_univ,Fintype.card_fin]; omega)
    obtain ⟨a,af⟩ := ne
    refine ⟨W,wt,a,af,?_,∅,empty_subset _,by omega,by simp⟩
    intro b bf
    obtain ⟨D,dw,eq,_⟩ := deletion a b W
    have := card_le_card dw
    omega
  let w := t-h
  obtain ⟨j,mass,S,sz,⟨a,af,cover⟩,overlap⟩ := ulam_sqrt_concentration
    (show n = d+(w+h) by omega) F ne ok cost cheap hp
  have jl : j ≤ h*r := by
    have val : 2^j ≤ (2:ℕ)^(h*r) := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (card_pos.mpr ne) (Nat.factorial_pos w))
      calc
        _ ≤ F.card*t.factorial := mass.trans big
        _ ≤ F.card*(w.factorial*(2^r)^h) :=
          Nat.mul_le_mul_left _ (UCost.fac (by omega) log)
        _ = _ := by rw [← pow_mul,mul_comm r h,mul_assoc]
    exact le_of_not_gt fun bad => val.not_gt (Nat.pow_lt_pow_right (by decide) bad)
  have supply (g : Word n) (keep : ∀ p ∈ F, p.trans g ∈ F) :
      ∃ D ⊆ S, D ⊆ S.image g ∧ Same a (a.trans g) D ∧ (S \ D).card ≤ 2*j+h := by
    have core : UGrow.Core F w 1 S a := by
      intro b bf
      obtain ⟨U,us,uw,eq⟩ := cover b bf
      exact ⟨U,us,by omega,eq⟩
    have moved := UGrow.carry keep core
    have meet : w < (S ∩ S.image g).card + h := by
      apply overlap _ (a.trans g)
      intro b bf
      obtain ⟨U,us,uw,eq⟩ := moved b bf
      exact ⟨U,us,by omega,eq⟩
    obtain ⟨T,ts,tw,same⟩ := cover _ (keep a af)
    refine ⟨T ∩ S.image g,inter_subset_left.trans ts,inter_subset_right,
      same.mono inter_subset_left,?_⟩
    have few : T \ S.image g ⊆ S \ (S ∩ S.image g) := by
      intro x hx
      exact mem_sdiff.mpr ⟨ts (mem_sdiff.mp hx).1,fun z => (mem_sdiff.mp hx).2 (mem_inter.mp z).2⟩
    have le := card_le_card few
    rw [card_sdiff_of_subset inter_subset_left] at le
    have := card_sdiff_add_card_inter T (S.image g)
    rw [card_sdiff_of_subset (inter_subset_left.trans ts)]
    omega
  obtain ⟨X,xs,loss,allFix⟩ := URigid.rigid F S a _ supply
  obtain ⟨V,vs,vw⟩ := Finset.exists_subset_card_eq (show w ≤ S.card by omega)
  obtain ⟨W,vw',_,wt⟩ := exists_subsuperset_card_eq (subset_univ V)
    (show V.card ≤ t by omega) (by simp [size])
  have drop (A : Pool n) (as' : A ⊆ S) : A.card ≤ (A ∩ V).card+j := by
    have sub : A \ V ⊆ S \ V := fun _ hx =>
      mem_sdiff.mpr ⟨as' (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    have le := card_le_card sub
    rw [card_sdiff_of_subset vs] at le
    have := card_sdiff_add_card_inter A V
    omega
  refine ⟨W,wt,a,af,?_,X ∩ V,inter_subset_right.trans vw',?_,?_⟩
  · intro b bf
    obtain ⟨T,ts,tw,same⟩ := cover b bf
    have sub : T ∩ V ⊆ W := inter_subset_right.trans vw'
    have up := dist_le (S := W) (U := W \ (T ∩ V)) (same.mono (by
      intro x hx
      by_contra ht'
      exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
        fun z => ht' (mem_inter.mp z).1⟩)))
    rw [card_sdiff_of_subset sub] at up
    have := drop T ts
    omega
  · have := drop X xs
    omega
  exact fun g keep x hx => allFix g keep x (mem_inter.mp hx).1
