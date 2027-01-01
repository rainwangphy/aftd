import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamPivotFamily
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# not_ulam_extreme_ranks

Topic: combinatorics   Node: 80a65dc6ad85

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Counterexample to using only the two outermost ranks at each end in the point-transitive case of ulam_no_drop_projection_gain. Experiments 97648, 97651, 97653 and 97660.

Even for a point-transitive inclusion-maximal anticode with no diameter drop, there need not be strict projection gain using only rows with the deleted symbol in one of the first or last two positions.
-/

namespace UExtreme
open Finset UBound
open UPivot (X P unpack away triple triple_of ordered agrees_zero)
abbrev Z := Fin 126
def codes (i : Z) : ℕ := (0x63626c63624c63644c636c4c626c4c6c6c4c031ea9031eb5031ed5031bd50323d50263d501322ed1322dd13225d13245d13645d12645d031b1a431b1b431b23431b634313634363634018b56c18b5ac18b6ac1896ac1916ac1316ac09995689994a89992a899b2a89b32a89332a80b195b0b196b0b192b0b132b0b632b09632b03468da34689a34691a346d1a348d1a368d1a0457324457364457664456e6444ae6448ae64054ccd854cd9854c9985499985699984a999816347616344e16348e16368e16468e16c68e022d59222d5b222d6b222dab2225ab2245ab203c65483c65a83c64a83c4ca83d8ca8378ca80d13368d13268d13668d12668d22668da266811dc8911dc9111dd9111db9111bb91123b9101d33241d33641d32641d26641da6641ba66405899d8589938589b385893385913385b133808f54488f54888f5a888f6a888dea8891ea88 >>> (21*i.val)) % 2097152
def shade (i : Z) : ℕ := (0x25292ce38c90294985049f2148d29494513e4a1ca463aa5190e4c9024d4488b6ca52011d25a25224812622515be52900a792d1291a41939322c1d2948266ca0994a320c8c993e1194a41396504ca4c >>> (5*i.val)) % 32
def block (q : ℕ) : Z :=
  ⟨(0x2041010458081040410d0224b0100346891e0481002044011a340810404108022c90104349121e04816020440126204121034908022040104583201e05396022040110204081034408242040d10342061005396060c4011020408100c408362040d101c68d10353b10204101045808104041100224b0104402091e04810020410104400810604188020c48106341091204990020410104201830624188022040110401171e07490022040104201880634408242040d103410f0806a10060c40110201830634188480c40d067078f1037a4602041010440081120498d02244812634109120499004401100440109102498804244892634109081099002041810620183062818a022040110241891e04509022018110201a70635a0a062040d10242040804216040c18106201830610190062040d11ec18d1034ffb0204b012c401173c41c1002244811a242091204989044ad8df0341170812690122448926242090810989044840d52209123c3750d122040b10242040810209022018110281a7061450a067897714782040804213062018110581a40610f9f061020409806891034993022cb01204020b3c40710082cf1020402091204989063780d1a3418b0611190082c20420402090810909064018d2034191063750d06102040840204081020906201a710a41a70643290067896252782040810213060c1810658183060c185060c2040614184081022f060c581204020b3c0c990082c993204021e204c810060c8032040183061018b080c204064021e0810810060c18d06f8183063419006102040840184081021006fc1f228501aa0669390067896b264c2040810210085447235682000810d10081020408682040810213 >>> (7*q)) % 128 % 126, by omega⟩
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
lemma size : F.card = 126 := by
  rw [F,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

def rot (x : X) (a : Word 7) : Word 7 := ((Equiv.addRight x).trans a.symm).symm

lemma r (x : X) (a : Word 7) (u : X) : (rot x a).symm u = a.symm (u+x) := rfl

lemma undo (x : X) (a : Word 7) : rot (-x) (rot x a) = a := by
  apply Equiv.symm_bijective.injective
  ext u : 1
  simp [r]

def index (x : X) (i : Z) : Z :=
  ⟨(i.val/7*7+(i.val%7+7-x.val)%7)%126,by omega⟩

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
      position 17 u < position 17 v → position 17 v < position 17 w → False := by
    decide +kernel
  have h := closed (-x) _ (mem 0)
  have g := closed (-x) _ (mem 17)
  refine ⟨_,h,_,g,le_antisymm ((dist_mono _ _ (subset_univ _)).trans
    (dist_of_lcs (anti _ h _ g))) ?_⟩
  by_contra! lt
  obtain ⟨u,v,w,hu,hv,hw,e,f,i,j⟩ := triple_of lt
  have ne (z : X) (hz : z ≠ x) : z+ -x ≠ 0 := by intro e; apply hz; exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])
  exact fail _ _ _ (ne u hu) (ne v hv) (ne w hw) e f i j

def outer (i : Z) : Bool := decide ((position i 0).val < 2 ∨ 5 ≤ (position i 0).val)

lemma cap (G : Fam 7) (sub : G ⊆ F)
    (h : ∀ a ∈ G, pos a 0 < 2 ∨ 5 ≤ pos a 0)
    (good : ∀ a ∈ G, ∀ b ∈ G, a ≠ b →
      0 < UBound.dist a b (away 0) ∧ UBound.dist a b (away 0) < 4) : G.card ≤ 18 := by
  have lt : ∀ i : Z, outer i → shade i < 18 := by decide +kernel
  have test : ∀ i j : Z, outer i → shade i = shade j →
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
  have edge (i : Z) (hi : i ∈ T) : outer i :=
    decide_eq_true (h _ (mem_filter.mp hi).2)
  rw [← im,card_image_of_injective _ inj,← card_range 18]
  apply card_le_card_of_injOn shade
  · exact fun i hi => mem_range.mpr (lt _ (edge i hi))
  intro i hi j hj eq
  by_contra ne
  have e := good _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 (inj.ne ne)
  rcases test i j (edge i hi) eq with same|bad
  · apply e.1.ne'
    apply agrees_zero
    intro u hu v hv
    exact same u v (by simpa [away] using hu) (by simpa [away] using hv)
  obtain ⟨u,v,w,hu,hv,hw,e₁,e₂,e₃,e₄⟩ := triple_of e.2
  exact bad _ _ _ hu hv hw e₁ e₂ e₃ e₄

end UExtreme

open UExtreme UBound Finset

theorem not_ulam_extreme_ranks :
    ¬ (∀ (n d : ℕ) (hd : 0 < d) (hn : d+2 < n) (F : Fam n)
      (ok : Anti F d) (mx : ∀ a ∉ F, ¬ Anti (insert a F) d)
      (nd : ∀ z : Fin n, ∃ i ∈ F, ∃ j ∈ F, UBound.dist i j (univ \ {z}) = d)
      (trans : ∀ x y : Fin n, ∃ g : Word n, g x = y ∧ ∀ a ∈ F, a.trans g ∈ F)
      (x : Fin n), ∃ G ⊆ F, F.card < n * G.card ∧
        (∀ a ∈ G, pos a x < 2 ∨ n ≤ pos a x + 2) ∧
        ∀ a ∈ G, ∀ b ∈ G, a ≠ b →
          0 < UBound.dist a b (univ \ {x}) ∧ UBound.dist a b (univ \ {x}) < d) := by
  intro h
  have tr : ∀ x y : Fin 7, ∃ g : Word 7, g x = y ∧ ∀ a ∈ UExtreme.F, a.trans g ∈ UExtreme.F := by
    intro x y
    exact ⟨(Equiv.addRight (x-y)).symm,by
      apply (Equiv.addRight (x-y)).symm_apply_eq.mpr
      simp,fun a ha => UExtreme.closed _ a ha⟩
  obtain ⟨G,sub,lt,edge,good⟩ := h 7 4 (by decide) (by decide) UExtreme.F UExtreme.anti UExtreme.maximal UExtreme.nodrop tr 0
  have le := UExtreme.cap G sub (fun a ha => by have := edge a ha; omega) good
  rw [UExtreme.size] at lt
  omega
