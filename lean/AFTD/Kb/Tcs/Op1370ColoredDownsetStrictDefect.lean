import AFTD.Prelude
import AFTD.Kb.Tcs.Op1370SeparatedSupportStrictDefect
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.G

/-!
# op1370_colored_downset_strict_defect

Topic: combinatorics   Node: e9791a48ea24

Provenance: helper lemma. arXiv:2611.37859, Section 4, Lemma 4.5. Version with a compatible coloring which can coarsen the components.

On a finite ground set let D and I be downsets and color C, their complementary intersection, compatibly with inclusions. If some W is missing from D with its complement missing from I, and the region C has two colors, then twice the common downset size strictly exceeds twice the size of C plus the number of oriented split complementary pairs.
-/

open Finset
namespace IncomparableSlice
noncomputable section
variable {α : Type*} [DecidableEq α]
theorem doubleBar {Q a : Finset α} (aq : a⊆Q) : Q \ (Q \ a) = a := by
  ext x; simp only [mem_sdiff]; constructor
  · intro ⟨q,h⟩; by_contra ne; exact h ⟨q,ne⟩
  · intro h; exact ⟨aq h,fun w => w.2 h⟩
theorem barInsert {Q a : Finset α} {x : α} (hx : x∉Q) (aq : a⊆Q) :
    insert x Q \ a=insert x (Q \ a) ∧ insert x Q \ insert x a=Q \ a := by
  have xa : x∉a := fun h => hx (aq h)
  constructor <;> ext y <;> by_cases eq : y=x <;> simp [eq,hx,xa]
  all_goals tauto
theorem sumBar (Q : Finset α) (f : Finset α → ℤ) :
    (∑ a∈Q.powerset,f (Q \ a))=∑ a∈Q.powerset,f a := by
  apply sum_bij' (fun a _ => Q \ a) (fun a _ => Q \ a)
  · intro a _; exact mem_powerset.mpr sdiff_subset
  · intro a _; exact mem_powerset.mpr sdiff_subset
  · intro a h; exact doubleBar (mem_powerset.mp h)
  · intro a h; exact doubleBar (mem_powerset.mp h)
  · intros; rfl

-- Use only four membership flags and their within-column color equalities.
def bad (p q : Prop) (i j : ℕ) := bit (p ∧ q ∧ i≠j)
theorem rectangle (p q r s : Prop) (i j k l : ℕ)
    (ij : p → q → i=j) (kl : r → s → k=l) :
    bad p s i l+bad q r j k ≤ bad p r i k+bad q s j l+
      bit (p ∧ s ∧ ¬q ∧ ¬r)+bit (q ∧ r ∧ ¬p ∧ ¬s) := by
  classical
  by_cases a : p <;> by_cases b : q <;> by_cases c : r <;> by_cases d : s
  all_goals simp_all [bad,bit] <;> split_ifs <;> omega
theorem remDom (d0 d1 i0 i1 e0 e1 j0 j1 : Prop)
    (d : d1 → d0) (i : i1 → i0) (e : e1 → e0) (j : j1 → j0) :
    bit ((d0 ∧ j1) ∧ (e1 ∧ i0) ∧ ¬(d1 ∧ j0) ∧ ¬(e0 ∧ i1)) ≤ bit (d0 ∧ i0 ∧ ¬d1 ∧ ¬i1) := by
  classical
  unfold bit
  split_ifs <;> first | omega | tauto
theorem rectangleMass (d0 d1 i0 i1 : Prop) (d : d1 → d0) (i : i1 → i0) :
    bit (d0 ∧ i0)+bit (d1 ∧ i1) =
      bit (d0 ∧ i1)+bit (d1 ∧ i0)+bit (d0 ∧ i0 ∧ ¬d1 ∧ ¬i1) := by
  classical
  by_cases a : d0 <;> by_cases b : d1 <;> by_cases c : i0 <;> by_cases e : i1 <;> simp_all [bit]
theorem restrictLower {Q : Finset α} {x : α} {D : Pred α} (h : lower (insert x Q) D) :
    lower Q D ∧ lower Q (liftAt x D) := by
  constructor
  · intro a b bq ab hd; exact h (bq.trans (subset_insert _ _)) ab hd
  · intro a b bq ab hd; exact h (insert_subset_insert _ bq) (insert_subset_insert _ ab) hd
theorem regs {Q a : Finset α} {x : α} (hx : x∉Q) (aq : a⊆Q) (D I : Pred α) :
    (reg (insert x Q) D I a ↔ reg Q D (liftAt x I) a) ∧
    (reg (insert x Q) D I (insert x a) ↔ reg Q (liftAt x D) I a) := by
  obtain ⟨l,r⟩ := barInsert hx aq
  simp [reg,liftAt,l,r]
theorem restrictComp {Q : Finset α} {x : α} (hx : x∉Q) {D I : Pred α} {c : Finset α→ℕ}
    (h : compatible (insert x Q) D I c) :
    compatible Q D (liftAt x I) c ∧ compatible Q (liftAt x D) I (liftAt x c) := by
  constructor
  · intro a aq b bq ha hb ab
    exact h _ (aq.trans (subset_insert _ _)) _ (bq.trans (subset_insert _ _))
      ((regs hx aq D I).1.mpr ha) ((regs hx bq D I).1.mpr hb) ab
  · intro a aq b bq ha hb ab
    exact h _ (insert_subset_insert _ aq) _ (insert_subset_insert _ bq)
      ((regs hx aq D I).2.mpr ha) ((regs hx bq D I).2.mpr hb) (insert_subset_insert _ ab)

theorem energySlice (Q : Finset α) (x : α) (hx : x∉Q) (D I : Pred α) (c : Finset α → ℕ)
    (hd : lower (insert x Q) D) (hi : lower (insert x Q) I) (hc : compatible (insert x Q) D I c) :
    energy Q D (liftAt x I) c+energy Q (liftAt x D) I (liftAt x c)≤energy (insert x Q) D I c := by
  classical
  let R (a : Finset α) := bit (D a ∧ I a ∧ ¬D (insert x a) ∧ ¬I (insert x a))
  have monot (J : Pred α) (h : lower (insert x Q) J) (a : Finset α) (aq : a⊆Q) :
      J (insert x a) → J a := h (insert_subset_insert _ aq) (subset_insert _ _)
  have same (a : Finset α) (aq : a⊆Q) :
      reg Q D (liftAt x I) a → reg Q (liftAt x D) I a → c a=c (insert x a) :=
    fun a0 a1 => hc _ (aq.trans (subset_insert _ _)) _ (insert_subset_insert _ aq)
      ((regs hx aq D I).1.mpr a0) ((regs hx aq D I).2.mpr a1) (subset_insert _ _)
  have each (a : Finset α) (aq : a⊆Q) :
      integrand Q D (liftAt x I) c a+integrand Q (liftAt x D) I (liftAt x c) a + R a - R (Q \ a)
        ≤ integrand (insert x Q) D I c a+integrand (insert x Q) D I c (insert x a) := by
    let b := Q \ a
    have bq : b⊆Q := sdiff_subset
    have ba : Q \ b=a := doubleBar aq
    let a0 := reg Q D (liftAt x I) a
    let a1 := reg Q (liftAt x D) I a
    let b0 := reg Q D (liftAt x I) b
    let b1 := reg Q (liftAt x D) I b
    have local' := rectangle a0 a1 b0 b1 _ _ _ _ (same a aq) (same b bq)
    have la := remDom (D a) (D (insert x a)) (I a) (I (insert x a)) (D b) (D (insert x b)) (I b) (I (insert x b))
      (monot D hd a aq) (monot I hi a aq) (monot D hd b bq) (monot I hi b bq)
    have lb := remDom (D b) (D (insert x b)) (I b) (I (insert x b)) (D a) (D (insert x a)) (I a) (I (insert x a))
      (monot D hd b bq) (monot I hi b bq) (monot D hd a aq) (monot I hi a aq)
    have A : bit (a0 ∧ b1 ∧ ¬a1 ∧ ¬b0)≤R a := by simpa only [a0,a1,b0,b1,reg,liftAt,ba,R] using la
    have B : bit (a1 ∧ b0 ∧ ¬a0 ∧ ¬b1)≤R b := by
      simpa only [a0,a1,b0,b1,reg,liftAt,ba,R,and_left_comm,and_comm,and_assoc] using lb
    have sums := rectangleMass (D a) (D (insert x a)) (I a) (I (insert x a)) (monot D hd a aq) (monot I hi a aq)
    obtain ⟨bar0,bar1⟩ := barInsert hx aq
    change insert x Q \ a=insert x b at bar0
    change insert x Q \ insert x a=b at bar1
    simp only [integrand,bar0,bar1,(regs hx aq D I).1,(regs hx aq D I).2,
      (regs hx bq D I).1,(regs hx bq D I).2]
    change 2*bit (D a ∧ I (insert x a))-2*bit a0-bad a0 b0 (c a) (c b)+
      (2*bit (D (insert x a) ∧ I a)-2*bit a1-bad a1 b1 (c (insert x a)) (c (insert x b)))+
      R a-R b ≤
      2*bit (D a ∧ I a)-2*bit a0-bad a0 b1 (c a) (c (insert x b))+
      (2*bit (D (insert x a) ∧ I (insert x a))-2*bit a1-bad a1 b0 (c (insert x a)) (c b))
    change _ = _ + _ + R a at sums
    omega
  have total := sum_le_sum (s:=Q.powerset) (f:=fun a =>
    integrand Q D (liftAt x I) c a+integrand Q (liftAt x D) I (liftAt x c) a+R a-R (Q \ a))
    (g:=fun a => integrand (insert x Q) D I c a+integrand (insert x Q) D I c (insert x a))
    (fun a ha => each a (mem_powerset.mp ha))
  simp only [sum_sub_distrib,sum_add_distrib] at total
  rw [sumBar Q R] at total
  simp only [add_sub_cancel_right] at total
  simpa only [energy,sum_powerset_insert hx] using total

theorem nonnegative (V : Finset α) (D I : Pred α) (c : Finset α→ℕ)
    (hd : lower V D) (hi : lower V I) (hc : compatible V D I c) : 0≤energy V D I c := by
  classical
  induction V using Finset.induction generalizing D I c with
  | empty =>
    simp [energy,integrand,reg,bit]
  | @insert x Q hx ih =>
    obtain ⟨d0,d1⟩ := restrictLower hd
    obtain ⟨i0,i1⟩ := restrictLower hi
    obtain ⟨c0,c1⟩ := restrictComp hx hc
    have s := energySlice Q x hx D I c hd hi hc
    have l := ih D (liftAt x I) c d0 i1 c0
    have r := ih (liftAt x D) I (liftAt x c) d1 i0 c1
    omega
end
end IncomparableSlice
open Finset IncomparableSlice

theorem op1370_colored_downset_strict_defect {α : Type*} [DecidableEq α]
    (V W : Finset α) (D I : Pred α) (c : Finset α→ℕ)
    (wv : W⊆V) (hd : lower V D) (hi : lower V I) (hc : compatible V D I c)
    (dw : ¬D W) (iw : ¬I (V\W)) (hdiv : diverse V D I c) :
    0<energy V D I c := by
  classical
  induction V using Finset.strongInductionOn generalizing W D I c with
  | _ V ih =>
    by_cases nonpos : 0<energy V D I c
    · exact nonpos
    apply op1370_separated_support_strict_defect V W D I c wv hd hi hc dw iw hdiv
    intro a av b bv ra rb x xv ax bx
    by_contra diff
    let Q := V.erase x
    have hx : x∉Q := notMem_erase _ _
    have restore : insert x Q=V := insert_erase xv
    have proper : Q⊂V := erase_ssubset xv
    have da : lower (insert x Q) D := restore.symm ▸ hd
    have ia : lower (insert x Q) I := restore.symm ▸ hi
    have ca : compatible (insert x Q) D I c := restore.symm ▸ hc
    have ra' : reg (insert x Q) D I a := restore.symm ▸ ra
    have rb' : reg (insert x Q) D I b := restore.symm ▸ rb
    obtain ⟨d0,d1⟩ := restrictLower da
    obtain ⟨i0,i1⟩ := restrictLower ia
    obtain ⟨c0,c1⟩ := restrictComp hx ca
    have left := nonnegative Q D (liftAt x I) c d0 i1 c0
    have right := nonnegative Q (liftAt x D) I (liftAt x c) d1 i0 c1
    have sum := energySlice Q x hx D I c da ia ca
    rw [restore] at sum
    by_cases xw : x∈W
    · let w := W.erase x
      let u := a.erase x
      let v := b.erase x
      have wq : w⊆Q := erase_subset_erase _ wv
      have uq : u⊆Q := erase_subset_erase _ av
      have vq : v⊆Q := erase_subset_erase _ bv
      have rw' : insert x w=W := insert_erase xw
      have ru : insert x u=a := insert_erase (ax.mpr xw)
      have rv : insert x v=b := insert_erase (bx.mpr xw)
      have mw : ¬liftAt x D w := by simpa only [liftAt,rw'] using dw
      have im : ¬I (Q\w) := by
        have eq := (barInsert hx wq).2
        rw [restore,rw'] at eq
        rwa [←eq]
      have gd : diverse Q (liftAt x D) I (liftAt x c) := by
        refine ⟨u,uq,v,vq,(regs hx uq D I).2.mp ?_,(regs hx vq D I).2.mp ?_,?_⟩
        · rwa [ru]
        · rwa [rv]
        · simpa only [liftAt,ru,rv] using diff
      have pos := ih Q proper w (liftAt x D) I (liftAt x c) wq d1 i0 c1 mw im gd
      omega
    · have wq : W⊆Q := subset_erase.mpr ⟨wv,xw⟩
      have aq : a⊆Q := subset_erase.mpr ⟨av,fun h => xw (ax.mp h)⟩
      have bq : b⊆Q := subset_erase.mpr ⟨bv,fun h => xw (bx.mp h)⟩
      have im : ¬liftAt x I (Q\W) := by
        have eq := (barInsert hx wq).1
        rw [restore] at eq
        simpa only [liftAt,←eq] using iw
      have gd : diverse Q D (liftAt x I) c := ⟨a,aq,b,bq,(regs hx aq D I).1.mp ra',
        (regs hx bq D I).1.mp rb',diff⟩
      have pos := ih Q proper W D (liftAt x I) c wq d0 i1 c0 dw im gd
      omega
