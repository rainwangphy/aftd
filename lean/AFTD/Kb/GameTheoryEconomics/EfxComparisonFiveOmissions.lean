import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxReleaseComparisonExists
import AFTD.Kb.GameTheoryEconomics.EfxReleaseComparison
import AFTD.Kb.GameTheoryEconomics.EfxReleaseCrossedOffers
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_comparison_five_omissions

Topic: fair_division   Node: 42349244b5ad

Provenance: helper lemma. OP-7, IN-4063. Counterexample at five agents to the proposal after efx_comparison_fixed_omission. Experiments 104323, 104333 and 104334. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

For every omitted agent e in the five-agent, eight-good market EfxFive.u the following hold. Values are strictly positive. There is a Pareto maximum of regular payments among occupied tables with some regular weakly preferring the free pile to her own seat, using scopeBest with own values as scores. Every such maximum has a willing regular. For every such willing h at that maximum there is a j distinct from h and e such that some one-good deletion from the seat of j is strictly more valuable to e than both the entire seat of h and the entire free pile. Here occupied means all goods partitioned with nonempty mutually EFX regular seats. Each agent values her own private good at 5 and the four other private goods at 1 each. The three common goods have values 5, 5 and 50.
-/

set_option maxHeartbeats 1800000
open Finset EfxTwin EfxRelease
namespace EfxFive
def Distinct (e p q r s : Fin 5) := p ≠ e ∧ q ≠ e ∧ r ≠ e ∧ s ≠ e ∧ q ≠ p ∧ r ≠ p ∧ s ≠ p ∧ r ≠ q ∧ s ≠ q ∧ s ≠ r
abbrev A (i : Fin 5) : Fin 8 := i.castAdd 3
def F : Fin 8 := 5
def G : Fin 8 := 6
def H : Fin 8 := 7

lemma aa (i j : Fin 5) : A i = A j ↔ i = j := by simp [A,Fin.ext_iff]
lemma af (i : Fin 5) : A i ≠ F := by simp [A,F,Fin.ext_iff] <;> omega
lemma ag (i : Fin 5) : A i ≠ G := by simp [A,G,Fin.ext_iff] <;> omega
lemma ah (i : Fin 5) : A i ≠ H := by simp [A,H,Fin.ext_iff] <;> omega
lemma fg : F ≠ G := by decide
lemma fh : F ≠ H := by decide
lemma gh : G ≠ H := by decide

def w (i : Fin 5) (x : Fin 8) : ℕ :=
  1 + (if x = A i then 4 else 0) + (if x = F then 4 else 0) +
    (if x = G then 4 else 0) + (if x = H then 49 else 0)

noncomputable def u (i : Fin 5) (g : Fin 8) : ℝ := w i g
def cash (i : Fin 5) (S : Bag 8) := ∑ g ∈ S, w i g

lemma pos (i : Fin 5) (x : Fin 8) : 0 < u i x := by
  have : 0 < w i x := by unfold w; omega
  unfold u
  exact_mod_cast this

lemma ua (i j : Fin 5) : u i (A j) = if j = i then 5 else 1 := by
  by_cases q : j = i <;> norm_num [u,w,aa,af,ag,ah,q]
lemma uf (i : Fin 5) : u i F = 5 := by norm_num [u,w,(af i).symm,fg,fh]
lemma ug (i : Fin 5) : u i G = 5 := by norm_num [u,w,(ag i).symm,fg.symm,gh]
lemma uh (i : Fin 5) : u i H = 50 := by norm_num [u,w,(ah i).symm,fh.symm,gh.symm]
lemma coins (i : Fin 5) (S : Bag 8) : EfxRelease.val u i S = (cash i S : ℝ) := by
  simp [EfxRelease.val,EfxTwin.V,additive_valuation,u,cash]

def bit (S : Bag 8) (g : Fin 8) : ℕ := if g ∈ S then 1 else 0
def pub (S : Bag 8) := bit S F + bit S G + bit S H

lemma bit1 (S : Bag 8) (x : Fin 8) : bit S x ≤ 1 := by unfold bit;split <;> omega
lemma mem1 {S : Bag 8} {x : Fin 8} : bit S x = 1 ↔ x ∈ S := by simp [bit]
lemma mem0 {S : Bag 8} {x : Fin 8} : bit S x = 0 ↔ x ∉ S := by simp [bit]

lemma form (i : Fin 5) (S : Bag 8) :
    cash i S = S.card + 4 * bit S (A i) + 4 * bit S F + 4 * bit S G + 49 * bit S H := by
  simp only [cash,w,sum_add_distrib,sum_ite_eq',sum_const,smul_eq_mul,mul_one,bit,mul_ite,mul_zero]

lemma unit (i : Fin 5) (x : Fin 8) : cash i {x} = w i x := by simp [cash]
lemma five (i : Fin 5) (x : Fin 8) (ne : x ≠ H) : w i x ≤ 5 := by
  by_cases a : x = A i
  · subst x; simp [w,af,ag,ah]
  by_cases f : x = F
  · subst x; simp [w,a,fg,fh]
  simp [w,a,f,ne] <;> split <;> omega

lemma sizes (i : Fin 5) (S : Bag 8) (small : cash i S ≤ 5) :
    ∀ x ∈ S, x = H → False := by
  intro x hx eq
  subst x
  have h := form i S
  rw [mem1.mpr hx] at h
  omega
end EfxFive

open Finset EfxTwin EfxRelease
namespace EfxFive

lemma sorted (e : Fin 5) (v : Fin 5 → ℕ) :
    ∃ p q r s : Fin 5, Distinct e p q r s ∧ v q ≤ v p ∧ v r ≤ v q ∧ v s ≤ v r := by
  have a : (univ.erase e).card = 4 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  obtain ⟨p,hp,top⟩ := (univ.erase e).exists_max_image v
    (card_pos.mp (by rw [a]; decide))
  have b : ((univ.erase e).erase p).card = 3 := by
    rw [card_erase_of_mem hp,a]
  obtain ⟨q,hq,second⟩ := ((univ.erase e).erase p).exists_max_image v
    (card_pos.mp (by rw [b]; decide))
  have c : (((univ.erase e).erase p).erase q).card = 2 := by
    rw [card_erase_of_mem hq,b]
  obtain ⟨r,hr,third⟩ := (((univ.erase e).erase p).erase q).exists_max_image v
    (card_pos.mp (by rw [c]; decide))
  have d : ((((univ.erase e).erase p).erase q).erase r).card = 1 := by
    rw [card_erase_of_mem hr,c]
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < ((((univ.erase e).erase p).erase q).erase r).card
    by rw [d]; decide)
  obtain ⟨qp,qa⟩ := mem_erase.mp hq
  obtain ⟨rq,rb⟩ := mem_erase.mp hr
  obtain ⟨rp,ra⟩ := mem_erase.mp rb
  obtain ⟨sr,sc⟩ := mem_erase.mp hs
  obtain ⟨sq,sb⟩ := mem_erase.mp sc
  obtain ⟨sp,sa⟩ := mem_erase.mp sb
  exact ⟨p,q,r,s,⟨(mem_erase.mp hp).1,(mem_erase.mp qa).1,(mem_erase.mp ra).1,
    (mem_erase.mp sa).1,qp,rp,sp,rq,sq,sr⟩,top q qa,second r rb,third s sc⟩

lemma rows (e p q r s : Fin 5) (hd : Distinct e p q r s) (i : Fin 5) :
    i = e ∨ i = p ∨ i = q ∨ i = r ∨ i = s := by
  obtain ⟨pe,qe,re,se,qp,rp,sp,rq,sq,sr⟩ := hd
  have eq : ({s,r,q,p,e} : Finset (Fin 5)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [pe,qe,re,se,qp,rp,sp,rq,sq,sr]
  have hi : i ∈ ({s,r,q,p,e} : Finset (Fin 5)) := by rw [eq]; exact mem_univ _
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with h|h|h|h|h
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inl h)
  exact .inl h

end EfxFive
namespace EfxFive
lemma goods (e p q r s : Fin 5) (hd : Distinct e p q r s) :
    ({A e,A p,A q,A r,A s,F,G,H} : Bag 8) = univ := by
  obtain ⟨pe,qe,re,se,qp,rp,sp,rq,sq,sr⟩ := hd
  apply eq_of_subset_of_card_le (subset_univ _)
  simp [aa,af,ag,ah,fg,fh,gh,pe.symm,qe.symm,re.symm,se.symm,
    qp.symm,rp.symm,sp.symm,rq.symm,sq.symm,sr.symm]

lemma five_partition_sum {e p q r s : Fin 5} {X : Table 5 8}
    (hd : Distinct e p q r s) (all : allGoods X) (w : Fin 8 → ℕ) :
    (∑ x ∈ X e, w x) + (∑ x ∈ X p, w x) + (∑ x ∈ X q, w x) +
      (∑ x ∈ X r, w x) + (∑ x ∈ X s, w x) = ∑ x : Fin 8, w x := by
  have cover : univ.biUnion X = univ := by
    ext x
    obtain ⟨i,xi⟩ := all.2 x
    exact iff_of_true (mem_biUnion.mpr ⟨i,mem_univ _,xi⟩) (mem_univ _)
  obtain ⟨pe,qe,re,se,qp,rp,sp,rq,sq,sr⟩ := hd
  have agents : ({e,p,q,r,s} : Finset (Fin 5)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [pe.symm,qe.symm,re.symm,se.symm,qp.symm,rp.symm,sp.symm,
      rq.symm,sq.symm,sr.symm]
  calc
    _ = ∑ i : Fin 5, ∑ x ∈ X i, w x := by
      rw [← agents]
      simp [sum_insert,pe.symm,qe.symm,re.symm,se.symm,qp.symm,rp.symm,sp.symm,
        rq.symm,sq.symm,sr.symm,add_assoc]
    _ = ∑ x ∈ univ.biUnion X, w x :=
      (sum_biUnion (f:=w) (fun i _ j _ ij => all.1 i j ij)).symm
    _ = _ := by rw [cover]

lemma five_card {e p q r s : Fin 5} {X : Table 5 8}
    (hd : Distinct e p q r s) (all : allGoods X) :
    (X e).card + (X p).card + (X q).card + (X r).card + (X s).card = 8 := by
  simpa using five_partition_sum hd all (fun _ => 1)

lemma five_bit {e p q r s : Fin 5} {X : Table 5 8}
    (hd : Distinct e p q r s) (all : allGoods X) (g : Fin 8) :
    bit (X e) g + bit (X p) g + bit (X q) g + bit (X r) g + bit (X s) g = 1 := by
  simpa [bit,sum_ite_eq'] using five_partition_sum hd all (fun x => if x = g then 1 else 0)

lemma attain (e p q r s : Fin 5) (hd : Distinct e p q r s) :
    ∃ Y, occupied u e Y ∧ scopeTest (EfxRelease.val u) e Y ∧
      EfxRelease.val u p (Y p) = 50 ∧ EfxRelease.val u q (Y q) = 10 ∧
      EfxRelease.val u r (Y r) = 7 ∧ EfxRelease.val u s (Y s) = 5 := by
  have rs := rows e p q r s hd
  have gs := goods e p q r s hd
  obtain ⟨pe,qe,re,se,qp,rp,sp,rq,sq,sr⟩ := hd
  let Y : Table 5 8 := fun i =>
    if i = e then {A s} else if i = p then {H} else
    if i = q then {A q,F} else if i = r then {A r,A e,A p} else {G}
  have ye : Y e = {A s} := if_pos rfl
  have yp : Y p = {H} := by simp [Y,pe]
  have yq : Y q = {A q,F} := by simp [Y,qe,qp]
  have yr : Y r = {A r,A e,A p} := by simp [Y,re,rp,rq]
  have ys : Y s = {G} := by simp [Y,se,sp,sq,sr]
  have fa (i) : F ≠ A i := (af i).symm
  have ga (i) : G ≠ A i := (ag i).symm
  have ha (i) : H ≠ A i := (ah i).symm
  have all : allGoods Y := by
    constructor
    · intro i j ij
      rcases rs i with hh|hh|hh|hh|hh <;> subst i <;>
        rcases rs j with jj|jj|jj|jj|jj <;> subst j <;>
        first | exact (ij rfl).elim | simp [ye,yp,yq,yr,ys,disjoint_insert_left,
          disjoint_singleton_left,aa,af,ag,ah,fa,ga,ha,fg,fh,gh,fg.symm,fh.symm,gh.symm,
          pe,qe,re,se,qp,rp,sp,rq,sq,sr,pe.symm,qe.symm,re.symm,se.symm,qp.symm,
          rp.symm,sp.symm,rq.symm,sq.symm,sr.symm]
    intro x
    have mem : x ∈ ({A e,A p,A q,A r,A s,F,G,H} : Bag 8) := by
      rw [gs]
      exact mem_univ _
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨r,by simp [yr]⟩
    · exact ⟨r,by simp [yr]⟩
    · exact ⟨q,by simp [yq]⟩
    · exact ⟨r,by simp [yr]⟩
    · exact ⟨e,by simp [ye]⟩
    · exact ⟨q,by simp [yq]⟩
    · exact ⟨s,by simp [ys]⟩
    exact ⟨p,by simp [yp]⟩
  have vp : EfxRelease.val u p (Y p) = 50 := by
    norm_num [yp,EfxRelease.val,EfxTwin.V,additive_valuation,uh]
  have vq : EfxRelease.val u q (Y q) = 10 := by
    norm_num [yq,EfxRelease.val,EfxTwin.V,additive_valuation,ua,uf,af]
  have vr : EfxRelease.val u r (Y r) = 7 := by
    norm_num [yr,EfxRelease.val,EfxTwin.V,additive_valuation,ua,aa,re,rp,pe.symm,re.symm,rp.symm]
  have vs : EfxRelease.val u s (Y s) = 5 := by
    norm_num [ys,EfxRelease.val,EfxTwin.V,additive_valuation,ug]
  have ve : EfxRelease.val u s (Y e) = 5 := by
    norm_num [ye,EfxRelease.val,EfxTwin.V,additive_valuation,ua]
  have reg (i : Fin 5) (ie : i ≠ e) : i = p ∨ i = q ∨ i = r ∨ i = s :=
    (rs i).resolve_left ie
  have pay (i : Fin 5) (ie : i ≠ e) : 5 ≤ EfxRelease.val u i (Y i) := by
    rcases reg i ie with hi|hi|hi|hi <;> subst i <;> norm_num [vp,vq,vr,vs]
  refine ⟨Y,⟨all,?_,?_⟩,⟨s,se,by rw [vs,ve]⟩,vp,vq,vr,vs⟩
  · intro i ie
    rcases reg i ie with hi|hi|hi|hi <;> subst i
    · exact ⟨H,by simp [yp]⟩
    · exact ⟨A q,by simp [yq]⟩
    · exact ⟨A r,by simp [yr]⟩
    exact ⟨G,by simp [ys]⟩
  intro i ie j je x hx
  rcases reg j je with hj|hj|hj|hj <;> subst j
  · rw [yp] at hx ⊢
    rw [mem_singleton.mp hx,erase_singleton]
    exact EfxRelease.monotone pos i (empty_subset _)
  · rw [yq] at hx ⊢
    refine le_trans ?_ (pay i ie)
    rcases mem_insert.mp hx with xq|xf
    · rw [xq,erase_insert (by simp [af])]
      norm_num [EfxTwin.V,additive_valuation,uf]
    rw [mem_singleton.mp xf,erase_insert_of_ne (af q),erase_singleton]
    by_cases qi : q = i <;> norm_num [EfxTwin.V,additive_valuation,ua,qi]
  · refine (EfxRelease.monotone pos i (erase_subset x (Y r))).trans ?_
    change EfxRelease.val u i (Y r) ≤ EfxRelease.val u i (Y i)
    rcases reg i ie with hi|hi|hi|hi <;> subst i
    · rw [vp]
      norm_num [yr,EfxRelease.val,EfxTwin.V,additive_valuation,ua,aa,re,rp,pe.symm]
    · rw [vq]
      norm_num [yr,EfxRelease.val,EfxTwin.V,additive_valuation,ua,aa,re,rp,pe.symm,
        rq,qe.symm,qp.symm]
    · exact le_rfl
    rw [vs]
    norm_num [yr,EfxRelease.val,EfxTwin.V,additive_valuation,ua,aa,re,rp,pe.symm,
      sr.symm,se.symm,sp.symm]
  rw [ys] at hx ⊢
  rw [mem_singleton.mp hx,erase_singleton]
  exact EfxRelease.monotone pos i (empty_subset _)

lemma sharp {e p q r s : Fin 5} {X : Table 5 8} (hd : Distinct e p q r s)
    (opt : scopeBest (EfxRelease.val u) u e X) (hp : cash p (X p) ≤ 50)
    (hq : cash q (X q) ≤ 10) (hr : cash r (X r) ≤ 7) (hs : cash s (X s) ≤ 5) :
    cash p (X p) = 50 ∧ cash q (X q) = 10 ∧ cash r (X r) = 7 ∧ cash s (X s) = 5 := by
  obtain ⟨Y,oy,test,vp,vq,vr,vs⟩ := attain e p q r s hd
  have up (i : Fin 5) (ie : i ≠ e) : EfxRelease.val u i (X i) ≤ EfxRelease.val u i (Y i) := by
    rcases (rows e p q r s hd i).resolve_left ie with rfl|rfl|rfl|rfl
    · rw [vp,coins]
      exact_mod_cast hp
    · rw [vq,coins]
      exact_mod_cast hq
    · rw [vr,coins]
      exact_mod_cast hr
    rw [vs,coins]
    exact_mod_cast hs
  have eq (i : Fin 5) (ie : i ≠ e) : (cash i (X i) : ℝ) = EfxRelease.val u i (Y i) := by
    rw [←coins]
    refine le_antisymm (up i ie) ?_
    by_contra! gt
    exact opt.2.2 Y oy test ⟨up,i,ie,gt⟩
  obtain ⟨pe,qe,re,se,_⟩ := hd
  have ep := (eq p pe).trans vp
  have eq' := (eq q qe).trans vq
  have er := (eq r re).trans vr
  have es := (eq s se).trans vs
  exact ⟨by exact_mod_cast ep,by exact_mod_cast eq',by exact_mod_cast er,by exact_mod_cast es⟩

variable {e p q r s h : Fin 5} {X : Table 5 8}

lemma control (hd : Distinct e p q r s) (opt : scopeBest (EfxRelease.val u) u e X)
    (he : h ≠ e) (will : EfxRelease.val u h (X h) ≤ EfxRelease.val u h (X e))
    (pq : cash q (X q) ≤ cash p (X p)) (qr : cash r (X r) ≤ cash q (X q))
    (rs : cash s (X s) ≤ cash r (X r)) :
    (∀ i, 1 ≤ (X i).card) ∧ cash s (X s) ≤ 5 ∧
    (∀ i, ∀ g ∈ X i, cash s ((X i).erase g) ≤ 5) := by
  have all := opt.1.1
  have sum := five_card hd all
  have ws : cash h (X h) ≤ cash h (X e) := by simpa only [coins,Nat.cast_le] using will
  have ne (i : Fin 5) : 1 ≤ (X i).card := by
    apply card_pos.mpr
    by_cases ie : i = e
    · subst i
      by_contra bad
      rw [not_nonempty_iff_eq_empty.mp bad] at will
      exact not_lt_of_ge will (EfxTwin.sm (pos h) (empty_ssubset.mpr (opt.1.2.1 h he)))
    exact opt.1.2.1 i ie
  have least (i : Fin 5) : cash s (X s) ≤ cash (if i = e then h else i) (X i) := by
    by_cases ie : i = e
    · rw [if_pos ie,ie]
      apply le_trans _ ws
      rcases (rows e p q r s hd h).resolve_left he with rfl|rfl|rfl|rfl <;> omega
    rw [if_neg ie]
    rcases (rows e p q r s hd i).resolve_left ie with rfl|rfl|rfl|rfl <;> omega
  have small : cash s (X s) ≤ 5 := by
    by_contra! gt
    have sizes' (i : Fin 5) : 2 ≤ (X i).card + bit (X i) H := by
      by_cases two : 2 ≤ (X i).card
      · omega
      have c : (X i).card = 1 := by have := ne i; omega
      obtain ⟨x,eq⟩ := card_eq_one.mp c
      by_cases xh : x = H
      · rw [eq,xh]; simp [bit]
      have v := least i
      rw [eq,unit] at v
      exact (not_lt_of_ge (v.trans (five _ x xh)) gt).elim
    have z := five_bit hd all H
    have Se := sizes' e
    have Sp := sizes' p
    have Sq := sizes' q
    have Sr := sizes' r
    have Ss := sizes' s
    omega
  refine ⟨ne,small,?_⟩
  have se := hd.2.2.2.1
  have clean := (efx_release_comparison (e:=e) pos
    (fun i => fun _ _ sub => EfxRelease.monotone pos i sub)).1 X opt
  intro i g gi
  have le : EfxRelease.val u s ((X i).erase g) ≤ EfxRelease.val u s (X s) := by
    by_cases ie : i = e
    · subst i; exact clean s se g gi
    exact opt.1.2.2 s se i ie g gi
  rw [coins,coins,Nat.cast_le] at le
  exact le.trans small

lemma shape {S : Bag 8} (test : ∀ g ∈ S, cash s (S.erase g) ≤ 5) :
    (H ∈ S → S = {H}) ∧ (0 < pub S → S.card ≤ 2) := by
  have trim (x : Fin 8) (hx : x ∈ S) (two : 2 ≤ S.card) :
      ∃ T : Bag 8, T.card + 1 = S.card ∧ x ∈ T ∧ cash s T ≤ 5 := by
    have ne : (S.erase x).Nonempty := by rw [← card_pos,card_erase_of_mem hx];omega
    obtain ⟨g,hg⟩ := ne
    obtain ⟨gx,gs⟩ := mem_erase.mp hg
    exact ⟨S.erase g,by rw [card_erase_of_mem gs];omega,mem_erase.mpr ⟨gx.symm,hx⟩,test g gs⟩
  have single (a : H ∈ S) : S = {H} := by
    by_cases big : 2 ≤ S.card
    · obtain ⟨T,_,ht,ct⟩ := trim H a big
      exact (sizes _ _ ct _ ht rfl).elim
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr a) (by simp;omega)).symm
  refine ⟨single,?_⟩
  intro has
  by_contra! gt
  by_cases big : H ∈ S
  · rw [single big] at gt; simp at gt
  by_cases f : F ∈ S
  · obtain ⟨T,c,t,lt⟩ := trim F f (by omega)
    rw [form,mem1.mpr t] at lt
    omega
  have g : G ∈ S := by
    by_contra no
    simp [pub,bit,big,f,no] at has
  obtain ⟨T,c,t,lt⟩ := trim G g (by omega)
  rw [form,mem1.mpr t] at lt
  omega

lemma upper (i : Fin 5) {S : Bag 8} (test : ∀ g ∈ S, cash s (S.erase g) ≤ 5)
    (c : S.card ≤ 4) :
    (cash i S ≤ 50) ∧ (10 < cash i S → H ∈ S) ∧
    (5 < cash i S → 2 ≤ S.card + bit S H) ∧
    (7 < cash i S → S.card ≤ 3 → 1 ≤ pub S) ∧
    (cash i S = 7 → 3 ≤ S.card) ∧
    (cash i S = 10 → 2 ≤ S.card ∧ ∀ x ∈ S, w i x = 5) := by
  have sz := shape test
  by_cases big : H ∈ S
  · rw [sz.1 big]
    norm_num [unit,w,bit,pub,fh.symm,gh.symm,(ah i).symm]
  have bitH := mem0.mpr big
  by_cases med : 0 < pub S
  · have sc := sz.2 med
    have lim : cash i S ≤ S.card*5 := by
      unfold cash
      calc
        _ ≤ ∑ _x ∈ S, (5:ℕ) := sum_le_sum (fun x hx => five i x fun ex => big (ex ▸ hx))
        _ = _ := by simp
    have base := form i S
    rw [bitH] at base
    refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
    intro tight
    refine ⟨by omega,?_⟩
    intro x hx
    have cost := five i x fun ex => big (ex ▸ hx)
    have rest : cash i (S.erase x) ≤ (S.erase x).card * 5 := by
      unfold cash
      calc
        _ ≤ ∑ _y ∈ S.erase x, (5:ℕ) := sum_le_sum (fun y hy => five i y
          fun ey => big (ey ▸ (mem_erase.mp hy).2))
        _ = _ := by simp
    have add : cash i (S.erase x) + w i x = cash i S := sum_erase_add _ _ hx
    rw [card_erase_of_mem hx] at rest
    omega
  have base := form i S
  have a := bit1 S (A i)
  unfold pub at med ⊢
  omega

lemma price_low {S : Bag 8} (pass : Pass (u s) (X s) S)
    (has : 0 < pub S) (two : 2 ≤ S.card) : 5 ≤ cash s (X s) := by
  have need (x : Fin 8) (hx : x ∈ S) (wx : 5 ≤ w s x) : 5 ≤ cash s (X s) := by
    have ne : (S.erase x).Nonempty := by rw [← card_pos,card_erase_of_mem hx];omega
    obtain ⟨g,hg⟩ := ne
    obtain ⟨gx,gs⟩ := mem_erase.mp hg
    have sub : {x} ⊆ S.erase g := singleton_subset_iff.mpr (mem_erase.mpr ⟨gx.symm,hx⟩)
    have le : EfxRelease.val u s {x} ≤ EfxRelease.val u s (X s) :=
      (EfxRelease.monotone pos s sub).trans (pass g gs)
    rw [coins,coins,Nat.cast_le,unit] at le
    exact wx.trans le
  by_cases f : F ∈ S
  · exact need F f (by unfold w; rw [if_pos (rfl : F = F)];omega)
  by_cases g : G ∈ S
  · exact need G g (by unfold w; rw [if_pos (rfl : G = G)];omega)
  have b : H ∈ S := by by_contra no; simp [pub,bit,no,f,g] at has
  exact need H b (by unfold w; rw [if_pos (rfl : H = H)];omega)

lemma scarce (hd : Distinct e p q r s) (opt : scopeBest (EfxRelease.val u) u e X)
    (he : h ≠ e) (will : EfxRelease.val u h (X h) ≤ EfxRelease.val u h (X e))
    (pq : cash q (X q) ≤ cash p (X p)) (qr : cash r (X r) ≤ cash q (X q))
    (rs : cash s (X s) ≤ cash r (X r)) :
    cash p (X p) = 50 ∧ cash q (X q) = 10 ∧ cash r (X r) = 7 ∧ cash s (X s) = 5 := by
  obtain ⟨ne,hs,test⟩ := control hd opt he will pq qr rs
  have ne0 := ne e
  have ne1 := ne p
  have ne2 := ne q
  have ne3 := ne r
  have ne4 := ne s
  have oc := opt.1
  have sm := five_card hd oc.1
  have hH := five_bit hd oc.1 H
  have ufst := upper p (test p) (by omega)
  have usnd := upper q (test q) (by omega)
  have uthd := upper r (test r) (by omega)
  have hq : cash q (X q) ≤ 10 := by
    by_contra! gt
    have hpH := mem1.mpr (ufst.2.1 (gt.trans_le pq))
    have hqH := mem1.mpr (usnd.2.1 gt)
    omega
  refine sharp hd opt ufst.1 hq ?_ hs
  by_contra! gt
  have sp := ufst.2.2.1 (by omega)
  have sq := usnd.2.2.1 (by omega)
  have sr := uthd.2.2.1 (by omega)
  have ap := ufst.2.2.2.1 (by omega) (by omega)
  have aq := usnd.2.2.2.1 (by omega) (by omega)
  have ar := uthd.2.2.2.1 (by omega) (by omega)
  have qe := hd.2.1
  have se := hd.2.2.2.1
  have tq : 2 ≤ (X q).card := by
    by_contra! lt
    have qh := mem1.mp (show bit (X q) H = 1 by omega)
    rw [(shape (test q)).1 qh,unit] at hq
    norm_num [w,fh.symm,gh.symm,(ah q).symm] at hq
  have low := price_low (oc.2.2 s se q qe) aq tq
  have spub : pub (X e) + pub (X p) + pub (X q) + pub (X r) + pub (X s) = 3 := by
    have f := five_bit hd oc.1 F
    have g := five_bit hd oc.1 G
    unfold pub
    omega
  have ez : pub (X e) = 0 := by omega
  have sz : pub (X s) = 0 := by omega
  have lim (i : Fin 5) : cash i (X e) ≤ 6 := by
    have a := bit1 (X e) (A i)
    rw [form]
    unfold pub at ez
    omega
  rw [coins,coins,Nat.cast_le] at will
  have wh : h = s := by
    have hi := will.trans (lim h)
    rcases (rows e p q r s hd h).resolve_left he with rfl|rfl|rfl|rfl <;> first | rfl | omega
  subst h
  have b := five_bit hd oc.1 (A s)
  have ve := form s (X e)
  have vs := form s (X s)
  unfold pub at ez sz
  omega

lemma obstruct (hd : Distinct e p q r s) (opt : scopeBest (EfxRelease.val u) u e X)
    (he : h ≠ e) (will : EfxRelease.val u h (X h) ≤ EfxRelease.val u h (X e))
    (pq : cash q (X q) ≤ cash p (X p)) (qr : cash r (X r) ≤ cash q (X q))
    (rs : cash s (X s) ≤ cash r (X r)) :
    ∃ j, j ≠ e ∧ j ≠ h ∧ ∃ x ∈ X j,
      max (EfxRelease.val u e (X e)) (EfxRelease.val u e (X h)) < EfxRelease.val u e ((X j).erase x) := by
  obtain ⟨ne,_,test⟩ := control hd opt he will pq qr rs
  obtain ⟨vp,vq,vr,vs⟩ := scarce hd opt he will pq qr rs
  have ne0 := ne e
  have ne1 := ne p
  have ne2 := ne q
  have ne3 := ne r
  have ne4 := ne s
  have sm := five_card hd opt.1.1
  have high := (upper p (test p) (by omega)).2.1 (by omega)
  have xp := (shape (test p)).1 high
  obtain ⟨cq,cost⟩ := (upper q (test q) (by omega)).2.2.2.2.2 vq
  have cr := (upper r (test r) (by omega)).2.2.2.2.1 vr
  have sz : (X r).card = 3 := by omega
  have all := rows e p q r s hd
  obtain ⟨pe,qe,re,se,qp,rp,sp,rq,sq,sr⟩ := hd
  obtain ⟨a,ea⟩ := card_eq_one.mp (show (X e).card = 1 by omega)
  obtain ⟨b,sb⟩ := card_eq_one.mp (show (X s).card = 1 by omega)
  have ah' : a ≠ H := by
    intro eq
    exact disjoint_left.mp (opt.1.1.1 p e pe) high (by simp [ea,eq])
  have bh' : b ≠ H := by
    intro eq
    exact disjoint_left.mp (opt.1.1.1 p s sp.symm) high (by simp [sb,eq])
  rw [coins,coins,Nat.cast_le,ea,unit] at will
  have bound := will.trans (five _ _ ah')
  have hs : h = s := by
    rcases (all h).resolve_left he with rfl|rfl|rfl|rfl <;> first | rfl | omega
  subst h
  have tar : A e ∈ X r := by
    obtain ⟨k,hk⟩ := opt.1.1.2 (A e)
    rcases all k with hk1|hk1|hk1|hk1|hk1 <;> subst k
    · rw [ea,mem_singleton] at hk
      rw [← hk] at will
      norm_num [w,aa,se.symm,af,ag,ah] at will
      omega
    · simp [xp,ah] at hk
    · have z := cost _ hk
      norm_num [w,aa,qe.symm,af,ag,ah] at z
    · exact hk
    rw [sb,mem_singleton] at hk
    rw [sb,unit,← hk] at vs
    norm_num [w,aa,se.symm,af,ag,ah] at vs
  have room : ((X r).erase (A e)).Nonempty := by
    rw [← card_pos,card_erase_of_mem tar,sz];decide
  obtain ⟨x,hx⟩ := room
  obtain ⟨xe,xr⟩ := mem_erase.mp hx
  have pay : 6 ≤ cash e ((X r).erase x) := by
    rw [form,mem1.mpr (mem_erase.mpr ⟨xe.symm,tar⟩),card_erase_of_mem xr,sz]
    omega
  refine ⟨r,re,sr.symm,x,xr,?_⟩
  rw [max_lt_iff,coins,coins,coins,Nat.cast_lt,Nat.cast_lt,ea,sb,unit,unit]
  exact ⟨lt_of_le_of_lt (five _ _ ah') (by omega),lt_of_le_of_lt (five _ _ bh') (by omega)⟩
end EfxFive

set_option maxHeartbeats 1800000
open Finset EfxTwin EfxRelease

theorem efx_comparison_five_omissions
    (e : Fin 5) :
    let u := EfxFive.u
    (∀ i x, 0 < u i x) ∧
    (∃ X, EfxRelease.scopeBest (EfxRelease.val u) u e X) ∧
    ∀ X, EfxRelease.scopeBest (EfxRelease.val u) u e X →
      (∃ h, h ≠ e ∧ EfxRelease.val u h (X h) ≤ EfxRelease.val u h (X e)) ∧
      ∀ h, h ≠ e → EfxRelease.val u h (X h) ≤ EfxRelease.val u h (X e) →
        ∃ j, j ≠ e ∧ j ≠ h ∧ ∃ x ∈ X j,
          max (EfxRelease.val u e (X e)) (EfxRelease.val u e (X h)) < EfxRelease.val u e ((X j).erase x) := by
  intro u
  have hu : ∀ i x, 0 < u i x := EfxFive.pos
  refine ⟨hu,?_,?_⟩
  · obtain ⟨X,hx,_⟩ := efx_release_comparison_exists (by decide : 2 ≤ 5) (by decide) u hu e
      (EfxRelease.val u) (fun i => fun _ _ sub => EfxRelease.monotone hu i sub)
    exact ⟨X,hx⟩
  intro X opt
  refine ⟨opt.2.1,?_⟩
  intro h he will
  obtain ⟨p,q,r,s,hd,pq,qr,rs⟩ := EfxFive.sorted e (fun i => EfxFive.cash i (X i))
  exact EfxFive.obstruct hd opt he will pq qr rs
