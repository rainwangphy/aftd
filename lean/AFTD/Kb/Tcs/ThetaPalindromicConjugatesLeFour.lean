import AFTD.Prelude
import AFTD.Kb.Tcs.ThetaFourSquarePrefixes
import AFTD.Kb.Tcs.ThetaCommutingSquarePrefixes
import AFTD.Kb.Tcs.Op4089ThetaPalindromicConjugatesOfPalindrome
import AFTD.Kb.Tcs.IsAntimorphicInvolution
import AFTD.Kb.Tcs.IsThetaPalindrome
import AFTD.Kb.Tcs.ThetaPalindromicConjugates
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# theta_palindromic_conjugates_le_four

Topic: combinatorics   Node: 39e830985b9d

Provenance: helper lemma. OP-4089, arXiv:2612.29551 Sections 4 and 7. New overlap argument for square prefixes of the image word, using the two conjugate forms in Section 4. The source asks whether five is sharp. IN-2588, experiment 74184.

Over any alphabet, a word which is not fixed by an antimorphic involution has at most four distinct conjugates fixed by that involution.
-/

set_option maxHeartbeats 3000000
namespace ThetaCuts
variable {α : Type*} {w c : List α}

lemma conjugate (θ : List α → List α) (inv : is_antimorphic_involution θ)
    (hc : c ∈ theta_palindromic_conjugates θ w) :
    ∃ u v : List α, w=u++v ∧ c=θ v++u ∧ θ u++v=θ v++u := by
  obtain ⟨⟨u,v,e,f⟩,h⟩ := hc
  rw [f,inv.1,inv.2] at h
  exact ⟨u,v,e,f,h⟩

lemma longEqual (θ : List α → List α) (inv : is_antimorphic_involution θ)
    {u v x y : List α} (eq : u++v=x++y)
    (a : θ u++v=θ v++u) (b : θ x++y=θ y++x)
    (large : u.length ≤ v.length) (ord : v.length ≤ y.length) :
    θ v++u=θ y++x := by
  have len := op_4089_length_theta θ inv.1 inv.2
  have lengths := congrArg List.length eq
  simp only [List.length_append] at lengths
  obtain ⟨z,hu,hy⟩ := peel eq.symm (by omega)
  obtain ⟨s,hvs,ev⟩ := peel a (by rw [len,len];exact large)
  have e : θ v ++ (θ z ++ x) = ((θ x ++ z) ++ s) ++ u := by
    rw [←List.append_assoc,←inv.1,←hy,←b,hy,ev]
    simp only [List.append_assoc]
  have r : (θ z++x).length = u.length := by rw [List.length_append,len,hu,List.length_append];omega
  have f := List.append_inj_right' e r
  rw [hy,inv.1,List.append_assoc,f]

lemma shortSquare (θ : List α → List α) (inv : is_antimorphic_involution θ)
    {u v : List α} (eq : w=u++v) (a : θ u++v=θ v++u) (sh : v.length ≤ u.length) :
    ∃ p, θ w=(θ v++θ v)++p ∧ θ p=p := by
  have len := op_4089_length_theta θ inv.1 inv.2
  obtain ⟨z,hz,eu⟩ := peel a.symm (by rw [len,len];exact sh)
  refine ⟨z,?_,?_⟩
  · rw [eq,inv.1,hz,List.append_assoc]
  rw [eu,inv.1] at hz
  exact List.append_cancel_left hz

end ThetaCuts
open ThetaCuts Finset

theorem theta_palindromic_conjugates_le_four {α : Type*} (θ : List α → List α)
    (inv : is_antimorphic_involution θ) (w : List α) (nw : ¬is_theta_palindrome θ w) :
    (theta_palindromic_conjugates θ w).ncard ≤ 4 := by
  classical
  by_contra! more
  have fin := Set.finite_of_ncard_ne_zero (show (theta_palindromic_conjugates θ w).ncard ≠ 0 by omega)
  rw [Set.ncard_eq_toFinset_card _ fin] at more
  let S := fin.toFinset
  have split (x : List α) (hx : x ∈ S) :=
    conjugate θ inv (show x ∈ theta_palindromic_conjugates θ w from (Set.Finite.mem_toFinset fin).mp hx)
  choose! u v hv using split
  let A := S.filter (fun x => (v x).length < (u x).length)
  let B := S.filter (fun x => ¬ (v x).length < (u x).length)
  have cmp (x) (hx : x ∈ B) (y) (hy : y ∈ B) (h : (v x).length ≤ (v y).length) : x=y := by
    obtain ⟨mx,lx⟩ := mem_filter.mp hx
    obtain ⟨my,ly⟩ := mem_filter.mp hy
    obtain ⟨ex,fx,gx⟩ := hv x mx
    obtain ⟨ey,fy,gy⟩ := hv y my
    exact fx.trans ((longEqual θ inv (ex.symm.trans ey) gx gy (le_of_not_gt lx) h).trans fy.symm)
  have small : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    rcases le_total (v x).length (v y).length with h|h
    · exact cmp x hx y hy h
    exact (cmp y hy x hx h).symm
  let lengths := A.image (fun x => (v x).length)
  have distinct : lengths.card = A.card := by
    apply card_image_iff.mpr
    intro x hx y hy hxy
    obtain ⟨ex,fx,_⟩ := hv x (mem_filter.mp hx).1
    obtain ⟨ey,fy,_⟩ := hv y (mem_filter.mp hy).1
    have e := ex.symm.trans ey
    have he := congrArg List.length e
    simp only [List.length_append] at he
    change (v x).length = (v y).length at hxy
    obtain ⟨eu,ev⟩ := List.append_inj e (by omega)
    exact fx.trans (by rw [eu,ev];exact fy.symm)
  have sum : A.card+B.card=S.card := card_filter_add_card_filter_not _
  have four : 4 ≤ lengths.card := by change 4 < S.card at more;omega
  let k := lengths.orderEmbOfCardLe four
  have roots (i : Fin 4) :
      ∃ a p : List α, a.length=k i ∧ θ w=(a++a)++p ∧ θ p=p := by
    obtain ⟨x,hx,hk⟩ := mem_image.mp (lengths.orderEmbOfCardLe_mem four i)
    obtain ⟨mx,lx⟩ := mem_filter.mp hx
    obtain ⟨ex,_,gx⟩ := hv x mx
    obtain ⟨p,ep,hp⟩ := shortSquare θ inv ex gx lx.le
    exact ⟨θ (v x),p,by rw [op_4089_length_theta θ inv.1 inv.2];exact hk,ep,hp⟩
  obtain ⟨a,p,la,ha,pa⟩ := roots 0
  obtain ⟨b,q,lb,hb,pb⟩ := roots 1
  obtain ⟨c,r,lc,hc,pc⟩ := roots 2
  obtain ⟨d,s,ld,hd,pd⟩ := roots 3
  have eq := theta_four_square_prefixes θ inv ha hb hc hd pa pb pc pd
    (by rw [la,lb];exact k.strictMono (by decide))
    (by rw [lb,lc];exact k.strictMono (by decide))
    (by rw [lc,ld];exact k.strictMono (by decide))
  rw [inv.2] at eq
  exact nw eq.symm
