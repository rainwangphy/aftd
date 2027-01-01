import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPivotFamily
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# not_ulam_single_adjacent_bin

Topic: combinatorics   Node: 997e2aebbc69

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Counterexample to choosing one neighbor or the two extreme positions in the direct projection problem. Experiments 97785, 97790 and 97791. Distinct from not_ulam_extreme_ranks, for which four extreme positions fail.

Even with point-transitive symmetry, maximality and no diameter drop at any one deletion, strict projection gain can fail if the deleted letter must always be next to one specified other letter, or always at one of the two ends. One may optimize the choice between all these options. This leaves unrestricted projection gain open.
-/

namespace UBin
open Finset UBound
open UPivot (X P unpack away triple triple_of ordered agrees_zero)
abbrev Z := Fin 63
def codes (i : Z) : ℕ := (0x86a7b086a6f086a4f086d4f084d4f090d4f005695b05696b05692b056d2b052d2b04ad2b014675a14676a1464ea146cea148cea128cea03c6c483c6c883c6d883c4d883d8d88378d880d53320d53260d53660d52660d6a660daa66015cc8915cc9115cd9115c99115b99116b99102539a42539b4253b3425273425a73424a73405ca16c5ca12c5ca42c5c942c5d942c5b942c0d1d448d1d488d1da88d1ba88d23a88da3a88 >>> (21*i.val)) % 2097152
def shade (y : X) (i : Z) : ℕ := (0x997999999399469199599998999999949295199699909993999999790299899999938299469999999979399959991269999999949999979990159999990899909599979999996929989929599019999999999849919499399939699999979399996999995999929498399698999997999209999099197919499999959999996509924999999997999998996904999929993999997999938999919159999979999992998690994999959999999891990996994399929999997991995993399999199909949299996999929199999349909996992999899993959999907 >>> (4*(63*y.val+i.val))) % 16
def block (q : ℕ) : Z :=
  ⟨(0x4804104104804104100804104d11e34f04d04804104105604104111d04104d12521204d04604104148b20320d13804104f11249204f20304104820b2032082cb21223411248f04f0c320304f1082033d410821249410b21249404804104104804104164804104f65ea8f04f04804104105604104110904104d10e10404d05604104148b20b20d10304104f11210404f2030410482032060c82c320b0cb11210404f0c320304f0c30c40d41031040cb10b104e4b04904104104704104164804104d41024c04c20821020865d09020d64920920d4102193cd0500410414896093cd0840410421041040492030410484836220d048b20b2280c41040560c30cf04f0c30e20d40c410411c0c41041360490410414c908915008804104225024f049208090b08c4908514508920920225021030941009720d489789b0d08965064225249064908b04104224b48b3c948948ba5e1021040560c80cf0560cb0cb3f90cb48b1fb10410410b0890410420890891420894c91421022490490880903420890891420894c91421021043c908b0972022494898c90894d014210210410908a62738224a48bc0944948bb1e10210412010221f05612f1043df10410410b10410410b082082042082082c020824c94021022494c90820823420820823c20821044021021044c90820824022492c960908210410210210410908263068224a2d06892c92f548b102104113282295d7628a2909c02c929348b2cb28b48b >>> (6*q)) % 64 % 63, by omega⟩
def position (i : Z) : P := unpack (codes i)

private lemma bij (i : Z) : Function.Bijective (position i) := by
  have h : ∀ j : Z, ∀ x y : X, position j x = position j y → x = y := by decide +kernel
  exact Finite.injective_iff_bijective.mp fun _ _ => h i _ _

noncomputable def row (i : Z) : Word 7 := (Equiv.ofBijective (position i) (bij i)).symm

lemma rpos (i : Z) : (row i).symm.toFun = position i := rfl

lemma inj : Function.Injective row := by
  let encode (p : P) : ℕ :=
    (p 0).val + 8*((p 1).val + 8*((p 2).val + 8*((p 3).val + 8*((p 4).val +
      8*((p 5).val + 8*(p 6).val)))))
  have ok : ∀ i : Z, encode (position i) = codes i := by unfold encode; decide +kernel
  have test : ∀ i j : Z, codes i = codes j → i = j := by decide +kernel
  intro i j e
  apply test i j
  rw [← ok,← ok,← rpos,← rpos,e]


noncomputable def F := univ.image row
lemma mem (i : Z) : row i ∈ F := mem_image_of_mem _ (mem_univ _)
lemma size : F.card = 63 := by
  rw [F,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

def rot (x : X) (a : Word 7) : Word 7 := ((Equiv.addRight x).trans a.symm).symm

lemma r (x : X) (a : Word 7) (u : X) : (rot x a).symm u = a.symm (u+x) := rfl

lemma undo (x : X) (a : Word 7) : rot (-x) (rot x a) = a := by
  apply Equiv.symm_bijective.injective
  ext u : 1
  simp [r]

def index (x : X) (i : Z) : Z :=
  ⟨(i.val/7*7+(i.val%7+7-x.val)%7)%63,by omega⟩

lemma rotate (x : X) (i : Z) : rot x (row i) = row (index x i) := by
  have test : ∀ k : X, ∀ j : Z, ∀ u : X,
      position j (u+k) = position (index k j) u := by decide +kernel
  exact Equiv.symm_bijective.injective (Equiv.ext (test x i))

lemma closed (x : X) (a : Word 7) (ha : a ∈ F) : rot x a ∈ F := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  rw [rotate]
  exact mem _

def pass (p q : P) : Bool :=
  decide (∃ v : X, (∃ u : X, p u < p v ∧ q u < q v) ∧
                     ∃ w : X, p v < p w ∧ q v < q w)

lemma pull (x : X) (a b : Word 7) (h : pass (rot x a).symm (rot x b).symm) :
    pass a.symm b.symm := by
  obtain ⟨v,⟨u,h₁,h₂⟩,w,h₃,h₄⟩ := of_decide_eq_true h
  exact decide_eq_true ⟨v+x,⟨u+x,h₁,h₂⟩,w+x,h₃,h₄⟩

lemma close (a b : Word 7) (h : UBound.dist a b univ ≤ 4) :
    pass a.symm b.symm := by
  obtain ⟨D,sub,eq,agree⟩ := deletion a b univ
  obtain ⟨u,_,v,_,w,_,h₁,h₂,h₃,h₄⟩ := ordered _ _
    (by rw [card_sdiff_of_subset sub,eq,card_univ,Fintype.card_fin]; omega) agree
  exact decide_eq_true ⟨v,⟨u,h₁,h₃⟩,w,h₂,h₄⟩

lemma anti : Anti F 4 := by
  have test : ∀ i : Z, position i 0 = 0 → ∀ j : Z,
      pass (position i) (position j) := by decide +kernel
  intro a ha b hb
  have h : pass a.symm b.symm := by
    let x : X := a 0
    apply pull x
    have e : (rot x a).symm 0 = 0 := by simp [r,x]
    obtain ⟨i,_,hi⟩ := mem_image.mp (closed x a ha)
    obtain ⟨j,_,hj⟩ := mem_image.mp (closed x b hb)
    rw [← hi] at e
    rw [← hi,← hj]
    exact test i e j
  obtain ⟨v,⟨u,h₁,h₂⟩,w,h₃,h₄⟩ := of_decide_eq_true h
  have sg : Same a b {u,v,w} := by
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    simp only [pos,Fin.lt_def] at h₁ h₂ h₃ h₄ ⊢
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> omega
  have bd := dist_le (U:=univ \ ({u,v,w} : Pool 7)) (S:=univ) (sg.mono (by simp))
  rw [dist_univ,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at bd
  have c : ({u,v,w} : Pool 7).card = 3 := by
    have uv : u ≠ v := fun e => h₁.ne (congrArg _ e)
    have vw : v ≠ w := fun e => h₃.ne (congrArg _ e)
    have uw : u ≠ w := fun e => (h₁.trans h₃).ne (congrArg _ e)
    simp [uv,vw,uw]
  omega

def idx (p : P) : ℕ :=
  let digit (i : X) := (univ.filter fun j : X => i < j ∧ p j < p i).card
  ((((digit 1*5+digit 2)*4+digit 3)*3+digit 4)*2+digit 5)
def readRanks (l : List X) : P := fun x => (0::l)[x.val]?.getD 0

lemma maximal (a : Word 7) (ha : a ∉ F) (ok : Anti (insert a F) 4) : False := by
  have check : ∀ l ∈ ([1,2,3,4,5,6] : List X).permutations',
      let p := readRanks l
      let q := position (block (idx p))
      (∀ u, p u = q u) ∨ pass p q ≠ true := by decide +kernel
  let x : X := a 0
  let b := rot x a
  let l : List X := [b.symm 1,b.symm 2,b.symm 3,b.symm 4,b.symm 5,b.symm 6]
  have zero : b.symm 0 = 0 := by simp [b,r,x]
  have perm := Equiv.Perm.map_finRange_perm b.symm
  change List.Perm (b.symm 0 :: l) [0,1,2,3,4,5,6] at perm
  rw [zero] at perm
  have hit := check l (List.mem_permutations'.mpr (List.Perm.cons_inv perm))
  have eq : readRanks l = b.symm.toFun := by
    funext u
    fin_cases u <;> first | rfl | exact zero.symm
  dsimp only at hit
  rw [eq] at hit
  let c := row (block (idx b.symm))
  change (∀ u, b.symm u = c.symm u) ∨ pass b.symm c.symm ≠ true at hit
  have hc : c ∈ F := mem _
  rcases hit with h|h
  · have eq : b = c := Equiv.symm_bijective.injective (Equiv.ext h)
    rw [← eq] at hc
    have := closed (-x) b hc
    rw [show b = rot x a from rfl,undo] at this
    exact ha this
  apply h
  apply pull (-x)
  rw [show b = rot x a from rfl,undo]
  exact close _ _ (dist_of_lcs
    (ok a (mem_insert_self _ _) _ (mem_insert_of_mem (closed (-x) c hc))))

lemma nodrop (x : X) : ∃ a ∈ F, ∃ b ∈ F, UBound.dist a b (away x) = 4 := by
  have fail : ∀ u v w : X, u ≠ 0 → v ≠ 0 → w ≠ 0 →
      position 0 u < position 0 v → position 0 v < position 0 w →
      position 5 u < position 5 v → position 5 v < position 5 w → False := by
    decide +kernel
  have h := closed (-x) _ (mem 0)
  have g := closed (-x) _ (mem 5)
  refine ⟨_,h,_,g,le_antisymm ((dist_mono _ _ (subset_univ _)).trans
    (dist_of_lcs (anti _ h _ g))) ?_⟩
  by_contra! lt
  obtain ⟨u,v,w,hu,hv,hw,e,f,i,j⟩ := triple_of lt
  have ne (z : X) (hz : z ≠ x) : z+ -x ≠ 0 := by intro e; apply hz; exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])
  exact fail _ _ _ (ne u hu) (ne v hv) (ne w hw) e f i j

def bin (y : X) (i : Z) : Bool :=
  decide (if y = 0 then (position i 0).val = 0 ∨ (position i 0).val + 1 = 7
          else (position i 0).val + 1 = (position i y).val ∨
               (position i y).val + 1 = (position i 0).val)

lemma cap (y : X) (G : Fam 7) (sub : G ⊆ F)
    (h : ∀ a ∈ G, if y = 0 then pos a 0 = 0 ∨ pos a 0 + 1 = 7
                    else pos a 0 + 1 = pos a y ∨ pos a y + 1 = pos a 0)
    (good : ∀ a ∈ G, ∀ b ∈ G, a ≠ b →
      0 < UBound.dist a b (away 0) ∧ UBound.dist a b (away 0) < 4) : G.card ≤ 9 := by
  have lt : ∀ z : X, ∀ i : Z, bin z i → shade z i < 9 := by decide +kernel
  have test : ∀ z : X, ∀ i : Z, bin z i → ∀ j : Z, shade z i = shade z j →
      (∀ u v : X, u ≠ 0 → v ≠ 0 →
        (position i u < position i v ↔ position j u < position j v)) ∨
      (∀ u v w : X, u ≠ 0 → v ≠ 0 → w ≠ 0 →
        position i u < position i v → position i v < position i w →
        position j u < position j v → position j v < position j w → False) := by
    decide +kernel
  let T := univ.filter fun i => row i ∈ G
  have im : T.image row = G := by
    ext a
    constructor
    · rintro ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hi).2
    intro ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp (sub ha)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,ha⟩)
  have edge (i : Z) (hi : i ∈ T) : bin y i :=
    decide_eq_true (h _ (mem_filter.mp hi).2)
  rw [← im,card_image_of_injective _ inj,← card_range 9]
  apply card_le_card_of_injOn (shade y)
  · exact fun i hi => mem_range.mpr (lt y _ (edge i hi))
  intro i hi j hj eq
  by_contra ne
  have e := good _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 (inj.ne ne)
  rcases test y i (edge i hi) j eq with same|bad
  · apply e.1.ne'
    apply agrees_zero
    intro u hu v hv
    exact same u v (by simpa [away] using hu) (by simpa [away] using hv)
  obtain ⟨u,v,w,hu,hv,hw,e₁,e₂,e₃,e₄⟩ := triple_of e.2
  exact bad _ _ _ hu hv hw e₁ e₂ e₃ e₄

end UBin

open UBin UBound Finset

theorem not_ulam_single_adjacent_bin :
    ¬ (∀ (n d : ℕ) (hd : 0 < d) (hn : d+2 < n) (F : Fam n)
      (ok : Anti F d) (mx : ∀ a ∉ F, ¬ Anti (insert a F) d)
      (nd : ∀ z : Fin n, ∃ i ∈ F, ∃ j ∈ F, UBound.dist i j (univ \ {z}) = d)
      (trans : ∀ x y : Fin n, ∃ g : Word n, g x = y ∧ ∀ a ∈ F, a.trans g ∈ F)
      (x : Fin n), ∃ y : Fin n, ∃ G ⊆ F, F.card < n * G.card ∧
        (∀ a ∈ G, if y = x then pos a x = 0 ∨ pos a x + 1 = n
                   else pos a x + 1 = pos a y ∨ pos a y + 1 = pos a x) ∧
        ∀ a ∈ G, ∀ b ∈ G, a ≠ b →
          0 < UBound.dist a b (univ \ {x}) ∧ UBound.dist a b (univ \ {x}) < d) := by
  intro h
  have tr : ∀ x y : Fin 7, ∃ g : Word 7, g x = y ∧ ∀ a ∈ UBin.F, a.trans g ∈ UBin.F := by
    intro x y
    exact ⟨(Equiv.addRight (x-y)).symm,by
      apply (Equiv.addRight (x-y)).symm_apply_eq.mpr
      simp,fun a ha => UBin.closed _ a ha⟩
  obtain ⟨y,G,sub,lt,edge,good⟩ := h 7 4 (by decide) (by decide) UBin.F UBin.anti UBin.maximal UBin.nodrop tr 0
  have le := UBin.cap y G sub edge good
  rw [UBin.size] at lt
  omega
