import AFTD.Prelude
import AFTD.Kb.Tcs.IsAntimorphicInvolution
import AFTD.Kb.Tcs.Op4089ThetaPalindromicConjugatesOfPalindrome

/-!
# theta_commuting_square_prefixes

Topic: combinatorics   Node: 300c7fe71e3c

Provenance: helper lemma. OP-4089, arXiv:2612.29551 Sections 4 and 7. New overlap argument for square prefixes of the image word, using the two conjugate forms in Section 4. The source asks whether five is sharp. IN-2588, experiment 74184.

Given an antimorphic involution, if a word begins with two squares of different root lengths, the roots commute, and both complementary suffixes are fixed by the involution, then the whole word is fixed.
-/

set_option maxHeartbeats 1800000
namespace ThetaCuts
variable {α : Type*}
lemma peel {a b c d : List α} (e : a++b = c++d) (h : a.length ≤ c.length) :
    ∃ z, c = a++z ∧ b = z++d := by
  rcases List.append_eq_append_iff.mp e with g|⟨z,hz,hd⟩
  · exact g
  have hh := congrArg List.length hz
  rw [List.length_append] at hh
  have nil : z = [] := List.length_eq_zero_iff.mp (by omega)
  subst z
  simp at hz hd
  exact ⟨[],by simp [hz,hd]⟩

lemma fixed {x y : List α} (hy : 0 < y.length) (a b : List α)
    (eq : a.length = b.length) (ha : a++x = y++a) (hb : b++x = y++b) : a=b := by
  generalize hn : a.length = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases low : a.length ≤ y.length
    · obtain ⟨u,hu,_⟩ := peel ha low
      obtain ⟨v,hv,_⟩ := peel hb (by omega)
      exact (List.append_inj (hu.symm.trans hv) eq).1
    obtain ⟨u,hu,he⟩ := peel ha.symm (by omega)
    obtain ⟨v,hv,hf⟩ := peel hb.symm (by omega)
    have e : u++x = y++u := he.symm.trans hu
    have f : v++x = y++v := hf.symm.trans hv
    rw [hu,hv,List.length_append,List.length_append] at eq
    rw [hu,List.length_append] at hn
    rw [hu,hv,ih u.length (by omega) u v (by omega) e f rfl]

lemma halfComm {z g : List α} (h : z++(g++g)=(g++g)++z) : z++g=g++z := by
  by_cases nil : g=[]
  · simp [nil]
  have nz : 0 < (g++g).length := by simp; have : g.length ≠ 0 := by simpa using nil
                                    omega
  refine fixed (x:=g++g) nz _ _ (by simp;omega) ?_ ?_
  · simpa only [List.append_assoc] using congrArg (fun t => t++g) h
  simpa only [List.append_assoc] using congrArg (fun t => g++t) h

def Sq (z : List α) : Prop := ∃ v, z=v++v

lemma parity (x y : List α) (h : x++y=y++x) : Sq x ∨ Sq y ∨ Sq (x++y) := by
  generalize hn : x.length + y.length = n
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    have main (a b : List α) (le : a.length ≤ b.length) (comm : a++b=b++a)
        (sum : a.length+b.length = n) : Sq a ∨ Sq b ∨ Sq (a++b) := by
      by_cases nil : a=[]
      · exact Or.inl ⟨[],nil⟩
      have nz : a.length ≠ 0 := by simpa using nil
      obtain ⟨z,eq,e⟩ := peel comm le
      have hz : a++z=z++a := eq.symm.trans e
      rw [eq,List.length_append] at sum
      rcases ih (a.length+z.length) (by omega) a z hz rfl with sa|⟨g,sg⟩|sab
      · exact Or.inl sa
      · have ag := halfComm (show a++(g++g)=(g++g)++a by rw [←sg,hz])
        refine Or.inr (Or.inr ⟨a++g,?_⟩)
        rw [eq,sg,List.append_assoc a g,←List.append_assoc g,←ag]
        simp only [List.append_assoc]
      exact Or.inr (Or.inl (eq.symm ▸ sab))
    rcases le_total x.length y.length with hl|hl
    · exact main x y hl h hn
    have r := main y x hl h.symm (by omega)
    rw [←h] at r
    rcases r with a|a|a <;> tauto

lemma square_middle {a b g : List α} (h : b++b = (a++a)++(g++g)) :
    a++g=g++a := by
  have len := congrArg List.length h
  simp only [List.length_append] at len
  rw [List.append_assoc] at h
  obtain ⟨z,bz,_⟩ := peel h.symm (by omega)
  rw [bz,List.length_append] at len
  rw [bz,List.append_assoc] at h
  have e := List.append_cancel_left h
  rw [←List.append_assoc,←List.append_assoc] at e
  have eq := List.append_inj e (by simp;omega)
  exact eq.2 ▸ eq.1.symm

lemma transport (θ : List α → List α) (inv : is_antimorphic_involution θ)
    (m z s : List α) (nz : 0 < z.length) (co : m++z=z++m)
    (ps : θ s=s) (pz : θ (z++s) = z++s) : θ (m++s)=m++s := by
  have flip := inv.1
  rw [flip,ps] at pz ⊢
  have xc : θ m ++ θ z = θ z ++ θ m := by rw [←flip,←flip,co]
  refine fixed (x:=θ z) nz _ _ ?_ ?_ ?_
  · simp [op_4089_length_theta θ flip inv.2, Nat.add_comm]
  · rw [List.append_assoc,xc,←List.append_assoc,pz,List.append_assoc]
  rw [List.append_assoc,pz,←List.append_assoc,co,List.append_assoc]

lemma splitroots {w a b p q : List α}
    (ha : w=(a++a)++p) (hb : w=(b++b)++q) (lt : a.length < b.length) :
    ∃ z, p=z++q ∧ b++b=(a++a)++z ∧ 0 < z.length ∧ z.length+2*a.length=2*b.length := by
  obtain ⟨z,e,f⟩ := peel (ha.symm.trans hb) (by simp;omega)
  have len := congrArg List.length e
  simp only [List.length_append] at len
  exact ⟨z,f,e,by omega,by omega⟩

lemma square_gap (θ : List α → List α) (inv : is_antimorphic_involution θ)
    {a b z s : List α} (nz : 0 < z.length)
    (bb : b++b=(a++a)++z) (ps : θ s=s) (pz : θ (z++s)=z++s) (sq : Sq z) :
    θ ((b++b)++s)=(b++b)++s := by
  obtain ⟨g,rfl⟩ := sq
  have co := square_middle bb
  apply transport θ inv _ (g++g) s nz _ ps pz
  rw [bb]
  have e : (a++a)++(g++g)=(g++g)++(a++a) := by
    have ag : a++(g++g)=(g++g)++a := by
      rw [←List.append_assoc,co,List.append_assoc,co,List.append_assoc]
    rw [List.append_assoc,ag,←List.append_assoc,ag,List.append_assoc]
  simpa only [List.append_assoc] using congrArg (fun t => t++(g++g)) e

end ThetaCuts
open ThetaCuts

theorem theta_commuting_square_prefixes {α : Type*} (θ : List α → List α)
    (inv : is_antimorphic_involution θ)
    {w a b p q : List α} (ha : w=(a++a)++p) (hb : w=(b++b)++q)
    (pa : θ p=p) (pb : θ q=q) (lt : a.length < b.length) (co : a++b=b++a) :
    θ w=w := by
  obtain ⟨z,bz,ez⟩ := peel co lt.le
  have ac : a++z=z++a := bz.symm.trans ez
  have h : b++b=(a++a)++(z++z) := by
    rw [bz,List.append_assoc,←List.append_assoc z,←ac]
    simp only [List.append_assoc]
  have e : p=(z++z)++q := by
    have h' := ha.symm.trans hb
    rw [h,List.append_assoc (a++a)] at h'
    exact List.append_cancel_left h'
  have nz : 0 < (z++z).length := by rw [bz,List.length_append] at lt; rw [List.length_append];omega
  rw [hb]
  exact square_gap θ inv nz h pb (e ▸ pa) ⟨z,rfl⟩
