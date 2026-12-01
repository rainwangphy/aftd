import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphRamseyNumber
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarFourInputReduction
import AFTD.Kb.Tcs.EvenCycleDiagonalRamseyUpperOnSubset
import AFTD.Kb.Tcs.MarkedCycleDegreeSumBound
import AFTD.Kb.Tcs.EvenLinkedDoubleStarLeavesOnSpine
import AFTD.Kb.Tcs.EvenLinkedDoubleStarRamseyNumberGe
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Delta

/-!
# even_linked_double_star_ramsey_conjecture

Topic: combinatorics   Node: 5819aa3732bb

Provenance: formalization of a published result. Source: Chaitanya Karamchedu, Mithra Karamchedu, Maria Klawe, Andrés Vindas-Meléndez, Ramsey Numbers of Most Even-Linked Double Stars, arXiv:2611.19632, Conjecture 1.

For all integers p, n, m with p at least 2, m at least 2 and n at least m, the two-color Ramsey number of the even-linked double star formed from a path on 2p vertices by attaching n leaves to one endpoint and m leaves to the other endpoint is max(2n + 2p - 1, n + 2m + 3p - 1).
-/

open SimpleGraph Classical
open scoped BigOperators
set_option maxHeartbeats 800000

private def ds1347_pair {V : Type*} (G : SimpleGraph V) (s t : ℕ) : Prop :=
  ∃ (u v : V) (A B : Finset V), u≠v ∧ Disjoint A B ∧ u∉A ∧ u∉B ∧ v∉A ∧ v∉B ∧
    A.card=s ∧ B.card=t ∧ (∀ a∈A, G.Adj u a) ∧ ∀ b∈B, G.Adj v b

private theorem ds1347_choose {V : Type*} [DecidableEq V] (L R : Finset V) (n m : ℕ)
    (hl : n ≤ L.card) (hr : m ≤ R.card) (hu : n+m ≤ (L ∪ R).card) :
    ∃ B ⊆ R, B.card=m ∧ n ≤ (L \ B).card := by
  by_cases h : m ≤ (R \ L).card
  · obtain ⟨B,hB,hc⟩ := Finset.exists_subset_card_eq h
    refine ⟨B,hB.trans Finset.sdiff_subset,hc,?_⟩
    have he : L \ B = L := by
      ext v; simp only [Finset.mem_sdiff]
      exact ⟨And.left,fun hv => ⟨hv,fun hb => (Finset.mem_sdiff.mp (hB hb)).2 hv⟩⟩
    rwa [he]
  · obtain ⟨B,hinc,hB,hc⟩ := Finset.exists_subsuperset_card_eq Finset.sdiff_subset (by omega : (R \ L).card ≤ m) hr
    refine ⟨B,hB,hc,?_⟩
    have he : L \ B = (L ∪ R) \ B := by
      ext v; simp only [Finset.mem_sdiff,Finset.mem_union]
      exact ⟨fun h => ⟨Or.inl h.1,h.2⟩,fun h => ⟨h.1.elim id
        (fun hr => by_contra fun hl => h.2 (hinc (Finset.mem_sdiff.mpr ⟨hr,hl⟩))),h.2⟩⟩
    rw [he,Finset.card_sdiff_of_subset (hB.trans Finset.subset_union_right),hc]
    omega

private noncomputable def ds1347_N {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) : Finset V :=
  by classical exact Finset.univ.filter (G.Adj u)
private theorem ds1347_mem {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    v∈ds1347_N G u ↔ G.Adj u v := by classical simp [ds1347_N]

private theorem ds1347_pools {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) {u v : V} (uv : u≠v)
    (s t : ℕ) (L R : Finset V) (left : L⊆(ds1347_N G u).erase v) (right : R⊆(ds1347_N G v).erase u)
    (lc : s ≤ L.card) (rc : t ≤ R.card) (joint : s+t ≤ (L∪R).card) : ds1347_pair G s t := by
  obtain ⟨B,br,bc,room⟩ := ds1347_choose L R s t lc rc joint
  obtain ⟨A,al,ac⟩ := Finset.exists_subset_card_eq room
  have la (x) (h : x∈A) := Finset.mem_erase.mp (left (Finset.mem_sdiff.mp (al h)).1)
  have rb (x) (h : x∈B) := Finset.mem_erase.mp (right (br h))
  exact ⟨u,v,A,B,uv,Finset.disjoint_left.mpr (fun x h h' => (Finset.mem_sdiff.mp (al h)).2 h'),
    fun h => ((ds1347_mem ..).mp (la u h).2).ne rfl,fun h => (rb u h).1 rfl,fun h => (la v h).1 rfl,
    fun h => ((ds1347_mem ..).mp (rb v h).2).ne rfl,ac,bc,
    fun x h => (ds1347_mem ..).mp (la x h).2,fun x h => (ds1347_mem ..).mp (rb x h).2⟩

private theorem ds1347_dis {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    Disjoint (ds1347_N G u) (ds1347_N Gᶜ u) :=
  Finset.disjoint_left.mpr fun x r b => ((ds1347_mem ..).mp b).2 ((ds1347_mem ..).mp r)

private theorem ds1347_deg_add {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    (ds1347_N G u).card+(ds1347_N Gᶜ u).card+1=Fintype.card V := by
  classical
  have eq : insert u (ds1347_N G u∪ds1347_N Gᶜ u)=Finset.univ := by
    ext x
    simp only [Finset.mem_insert,Finset.mem_union,ds1347_mem,Finset.mem_univ,iff_true,compl_adj]
    by_cases e : x=u
    · exact Or.inl e
    · exact Or.inr (Classical.em _ |>.imp_right (fun h => ⟨Ne.symm e,h⟩))
  have ne : u∉ds1347_N G u ∪ ds1347_N Gᶜ u := by simp [ds1347_mem]
  have card := congrArg Finset.card eq
  rwa [Finset.card_insert_of_notMem ne,Finset.card_union_of_disjoint (ds1347_dis G u),Finset.card_univ] at card

private theorem ds1347_row_split {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (u x : V) :
    ((ds1347_N G x)∩(ds1347_N G u)).card+((ds1347_N G x)∩(ds1347_N Gᶜ u)).card=((ds1347_N G x).erase u).card := by
  have d := (ds1347_dis G u).mono (Finset.inter_subset_right (s₁:=ds1347_N G x)) (Finset.inter_subset_right (s₁:=ds1347_N G x))
  rw [←Finset.card_union_of_disjoint d]
  congr 1
  ext y
  simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_erase,ds1347_mem,compl_adj]
  constructor
  · rintro (⟨xy,uy⟩|⟨xy,uy,_⟩)
    · exact ⟨uy.ne.symm,xy⟩
    · exact ⟨Ne.symm uy,xy⟩
  · rintro ⟨yu,xy⟩
    by_cases uy : G.Adj u y
    · exact Or.inl ⟨xy,uy⟩
    · exact Or.inr ⟨xy,Ne.symm yu,uy⟩

private theorem ds1347_cut_bound {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    {s t : ℕ} (none : ¬ds1347_pair G s t) {u x : V} (ux : u≠x)
    (left : s ≤ ((ds1347_N G u).erase x).card) (right : t ≤ ((ds1347_N G x).erase u).card) :
    ((ds1347_N G u).erase x).card+((ds1347_N G x)∩(ds1347_N Gᶜ u)).card < s+t := by
  classical
  let L := (ds1347_N G u).erase x
  let R := (ds1347_N G x).erase u
  let Y := ds1347_N Gᶜ u
  have sub : L∪(ds1347_N G x ∩ Y) ⊆ L∪R := by
    apply Finset.union_subset_union_right
    intro y h
    obtain ⟨xy,uy⟩ := Finset.mem_inter.mp h
    exact Finset.mem_erase.mpr ⟨((ds1347_mem ..).mp uy).ne.symm,xy⟩
  have disj : Disjoint L (ds1347_N G x ∩ Y) := (ds1347_dis G u).mono (Finset.erase_subset ..) Finset.inter_subset_right
  have low := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj] at low
  exact lt_of_not_ge fun h => none (ds1347_pools G ux s t L R (fun _ a=>a) (fun _ a=>a) left right (h.trans low))

private theorem ds1347_cut_flip {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (X Y : Finset V) :
    (∑ x∈X, ((ds1347_N G x)∩Y).card) = ∑ y∈Y, ((ds1347_N G y)∩X).card := by
  classical
  have filt (x : V) (S : Finset V) : ds1347_N G x ∩ S = S.filter (G.Adj x) := by ext v; simp [ds1347_mem,and_comm]
  have filt' (y : V) : ds1347_N G y ∩ X = X.filter (fun x => G.Adj x y) := by ext x;simp [ds1347_mem,adj_comm,and_comm]
  simp_rw [filt' _]
  simp_rw [filt]
  exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj

private theorem ds1347_equal_cut_arith {s t d e q h : ℕ} (ht : 3 ≤ t) (qs : s ≤ q) (qt : 2*t-1 ≤ q)
    (de : d=s+h) (qe : q=e+h) (hp : 1 ≤ h) (small : h<t) (cut : e*(q-t+1) ≤ d*(t-h)) :
    h=1 ∧ q=s ∧ s=2*t-1 := by
  have z : q-t+1+t=q+1 := by omega
  have a : h+(t-h)=t := by omega
  have u : 2*t-1+(q-(2*t-1))=q := by omega
  have b : q-s+s=q := by omega
  have c : h-1+1=h := by omega
  have tt : 2*t-1+1=2*t := by omega
  have id : e*(q-t+1) + 0 = d*(t-h)+q*(q-(2*t-1))+h*(h-1)+(q-s)*(t-h) := by
    zify
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
      Nat.cast_sub (by omega : t ≤ q),Nat.cast_sub (by omega : h ≤ t),Nat.cast_sub qt,
      Nat.cast_sub (by omega : 1 ≤ 2*t),Nat.cast_sub hp,Nat.cast_sub qs]
    have hq : (q:ℤ)=(e:ℤ)+(h:ℤ) := by exact_mod_cast qe
    have hd : (d:ℤ)=(s:ℤ)+(h:ℤ) := by exact_mod_cast de
    rw [hq,hd];ring
  have eq1 : h*(h-1)=0 := by omega
  have eq2 : q*(q-(2*t-1))=0 := by omega
  have eq3 : (q-s)*(t-h)=0 := by omega
  rcases Nat.mul_eq_zero.mp eq1 with h1|h1 <;>
    rcases Nat.mul_eq_zero.mp eq2 with h2|h2 <;>
    rcases Nat.mul_eq_zero.mp eq3 with h3|h3 <;> omega

private theorem ds1347_sparse {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    (H : Finset V) {s t : ℕ} (ht : 3 ≤ t) (st : t ≤ s) (size : s+2*t-1 ≤ H.card)
    (sparse : ∀ x∈H, ((ds1347_N G x)∩H).card ≤ t-1) : ds1347_pair Gᶜ s t := by
  classical
  let R := fun x => ds1347_N G x ∩ H
  obtain ⟨a,ah⟩ := Finset.card_pos.mp (show 0<H.card by omega)
  obtain ⟨C,cr,cc⟩ := Finset.exists_subset_card_eq (s:=R a) (min_le_right 2 _)
  let bad := insert a (C.biUnion R)
  have small := Finset.card_biUnion_le_card_mul C R (t-1) (fun x hx => sparse x (Finset.mem_inter.mp (cr hx)).2)
  have badsmall := Finset.card_insert_le a (C.biUnion R)
  have c2 : C.card ≤ 2 := cc.trans_le (min_le_left ..)
  have ban : bad.card < H.card := by
    have := Nat.mul_le_mul_right (t-1) c2
    dsimp [bad]; omega
  obtain ⟨b,hb⟩ := Finset.sdiff_nonempty_of_card_lt_card ban
  obtain ⟨bh,good⟩ := Finset.mem_sdiff.mp hb
  have ba : b≠a := fun h => good (h ▸ Finset.mem_insert_self ..)
  have common : R a ∩ R b ⊆ R a \ C := by
    intro x hx
    obtain ⟨ax,bx⟩ := Finset.mem_inter.mp hx
    apply Finset.mem_sdiff.mpr
    exact ⟨ax, fun cx => good (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x,cx,
      Finset.mem_inter.mpr ⟨(ds1347_mem ..).mpr ((ds1347_mem ..).mp (Finset.mem_inter.mp bx).1).symm,bh⟩⟩))⟩
  have commonSmall := Finset.card_le_card common
  rw [Finset.card_sdiff_of_subset cr,cc] at commonSmall
  have asmall := sparse a ah
  change (R a).card ≤ t-1 at asmall
  have bsmall := sparse b bh
  change (R b).card ≤ t-1 at bsmall
  let P := (H.erase a).erase b
  let L := P \ R a
  let T := P \ R b
  have pc : P.card+2=H.card := by
    have h₁ := Finset.card_erase_add_one ah
    have h₂ := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ba,bh⟩ : b∈H.erase a)
    dsimp [P];omega
  have unionEq : L∪T=P\(R a∩R b) := by ext x;simp [L,T];tauto
  have missing (S : Finset V) : P.card ≤ (P\S).card+S.card := by
    rw [Finset.card_sdiff]
    have := Finset.card_le_card (Finset.inter_subset_left : S∩P⊆S)
    omega
  have memb (x : V) (px : x∈P) : x≠a ∧ x≠b ∧ x∈H := by
    obtain ⟨xb,xa⟩ := Finset.mem_erase.mp px
    obtain ⟨xa,h⟩ := Finset.mem_erase.mp xa
    exact ⟨xa,xb,h⟩
  apply ds1347_pools Gᶜ ba.symm s t L T
  · intro x hx
    obtain ⟨px,rx⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨xa,xb,xh⟩ := memb _ px
    exact Finset.mem_erase.mpr ⟨xb,(ds1347_mem ..).mpr ⟨Ne.symm xa,fun e => rx (Finset.mem_inter.mpr ⟨(ds1347_mem ..).mpr e,xh⟩)⟩⟩
  · intro x hx
    obtain ⟨px,rx⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨xa,xb,xh⟩ := memb _ px
    exact Finset.mem_erase.mpr ⟨xa,(ds1347_mem ..).mpr ⟨Ne.symm xb,fun e => rx (Finset.mem_inter.mpr ⟨(ds1347_mem ..).mpr e,xh⟩)⟩⟩
  · have := missing (R a)
    dsimp [L];omega
  · have := missing (R b)
    dsimp [T];omega
  · rw [unionEq]
    have := missing (R a ∩ R b)
    omega

private theorem ds1347_high {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    {s t : ℕ} (ht : 3 ≤ t) (st : t ≤ s) (sz : s+2*t ≤ Fintype.card V) (u : V)
    (big : s+t+1 ≤ (ds1347_N G u).card) (none : ¬ds1347_pair G s t) : ds1347_pair Gᶜ s t := by
  classical
  let H := Finset.univ.erase u
  have hcard : H.card + 1=Fintype.card V := by simpa [H] using (Finset.card_erase_add_one (Finset.mem_univ u))
  apply ds1347_sparse G H ht st (by omega)
  intro x hx
  have xu := (Finset.mem_erase.mp hx).1
  have eq : ds1347_N G x ∩ H=(ds1347_N G x).erase u := by ext v;simp [H,and_comm]
  rw [eq]
  by_contra! large
  have ll := Finset.pred_card_le_card_erase (s:=ds1347_N G u) (a:=x)
  have hcut := ds1347_cut_bound G none (Ne.symm xu) (by omega) (by omega)
  omega


private theorem ds1347_cut_colors {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (x : V) (Y : Finset V) (away : x∉Y) :
    (ds1347_N G x ∩ Y).card + (ds1347_N Gᶜ x ∩ Y).card = Y.card := by
  have dis := (ds1347_dis G x).mono (Finset.inter_subset_left (s₂:=Y)) (Finset.inter_subset_left (s₂:=Y))
  rw [←Finset.card_union_of_disjoint dis]
  congr 1
  ext y
  simp only [Finset.mem_union,Finset.mem_inter,ds1347_mem,compl_adj]
  constructor
  · rintro (⟨_,h⟩|⟨_,h⟩) <;> exact h
  · intro h
    by_cases e : G.Adj x y
    · exact Or.inl ⟨e,h⟩
    · exact Or.inr ⟨⟨fun eq => away (eq ▸ h),e⟩,h⟩

private theorem ds1347_low_y {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    {s t : ℕ} {u y : V} (hy : y∈ds1347_N Gᶜ u) (none : ¬ds1347_pair G s t)
    (dl : s ≤ (ds1347_N G u).card) (degree : t ≤ (ds1347_N G y).card) :
    (ds1347_N G u).card+((ds1347_N G y)∩(ds1347_N Gᶜ u)).card < s+t := by
  have e := (ds1347_mem ..).mp hy
  have uy : u∉ds1347_N G y := fun h => e.2 ((ds1347_mem ..).mp h).symm
  have yu : y∉ds1347_N G u := fun h => e.2 ((ds1347_mem ..).mp h)
  have h := ds1347_cut_bound G none e.1
  simpa only [Finset.erase_eq_of_notMem yu,Finset.erase_eq_of_notMem uy] using
    h (by simpa [yu] using dl) (by simpa [uy] using degree)

private theorem ds1347_lower_x_of_y {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    {s t d e : ℕ} {u y : V} (hy : y∈ds1347_N Gᶜ u) (none : ¬ds1347_pair G s t)
    (dc : (ds1347_N G u).card=d) (dl : s ≤ d) (et : t ≤ e) (deg : e ≤ (ds1347_N G y).card) :
    e+d+1 ≤ ((ds1347_N G y)∩(ds1347_N G u)).card+s+t := by
  have bounded := ds1347_low_y G hy none (dc.trans_ge dl) (et.trans deg)
  have spl := ds1347_row_split G u y
  have uy : u∉ds1347_N G y := fun h => ((ds1347_mem ..).mp hy).2 ((ds1347_mem ..).mp h).symm
  rw [Finset.erase_eq_of_notMem uy] at spl
  omega

private theorem ds1347_regular {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    {s t : ℕ} (ht : 3 ≤ t) (bound : s+2*t ≤ Fintype.card V) (other : 2*s+1 ≤ Fintype.card V)
    (u : V) (cap : ∀ x, (ds1347_N G x).card ≤ s ∧ (ds1347_N Gᶜ x).card ≤ s)
    (red : ¬ds1347_pair G s t) (blue : ¬ds1347_pair Gᶜ s t) : False := by
  classical
  have reg (x : V) : (ds1347_N G x).card=s ∧ (ds1347_N Gᶜ x).card=s := by
    have eq := ds1347_deg_add G x
    obtain ⟨l,r⟩ := cap x
    omega
  have rel : 2*t-1 ≤ s := by
    have eq := ds1347_deg_add G u
    obtain ⟨l,r⟩ := reg u
    omega
  let X := ds1347_N G u
  let Y := ds1347_N Gᶜ u
  have xc : X.card=s := (reg u).1
  have yc : Y.card=s := (reg u).2
  have lower (y : V) (hy : y∈Y) : s-t+1 ≤ (ds1347_N G y ∩ X).card := by
    have := ds1347_lower_x_of_y G hy red xc (le_refl s) (by omega : t ≤ s) (reg y).1.ge
    dsimp [X];omega
  have upper (x : V) (hx : x∈X) : (ds1347_N G x ∩ Y).card ≤ t-1 := by
    have hx' : x∈ds1347_N Gᶜᶜ u := by simpa using hx
    have low := ds1347_lower_x_of_y Gᶜ hx' blue yc (le_refl s) (by omega : t ≤ s) (reg x).2.ge
    have eq := ds1347_cut_colors G x Y (fun hy => Finset.disjoint_left.mp (ds1347_dis G u) hx hy)
    change s+s+1 ≤ (ds1347_N Gᶜ x ∩ Y).card+s+t at low
    omega
  have a := Finset.card_nsmul_le_sum Y (fun y => (ds1347_N G y ∩ X).card) (s-t+1) lower
  have b := Finset.sum_le_card_nsmul X (fun x => (ds1347_N G x ∩ Y).card) (t-1) upper
  rw [ds1347_cut_flip G X Y] at b
  simp only [nsmul_eq_mul,xc,yc,Nat.cast_id] at a b
  have := Nat.mul_lt_mul_of_pos_left (by omega : t-1<s-t+1) (by omega : 0<s)
  omega

private theorem ds1347_min_degree {V : Type*} [Fintype V] (G : SimpleGraph V) {d e : ℕ}
    (order : Fintype.card V=d+e+1) (cap : ∀ x, (ds1347_N G x).card ≤ d ∧ (ds1347_N Gᶜ x).card ≤ d)
    (x : V) : e ≤ (ds1347_N G x).card ∧ e ≤ (ds1347_N Gᶜ x).card := by
  have := ds1347_deg_add G x
  obtain ⟨r,b⟩ := cap x
  omega

private theorem ds1347_profile {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    {s t d e q h : ℕ} (ht : 3 ≤ t) (qs : s ≤ q) (qt : 2*t-1 ≤ q) (de : d=s+h) (qe : q=e+h)
    (hp : 1 ≤ h) (small : h<t) (room : t+1 ≤ e) (u : V) (uc : (ds1347_N G u).card=d)
    (order : Fintype.card V=d+e+1) (cap : ∀ x, (ds1347_N G x).card ≤ d ∧ (ds1347_N Gᶜ x).card ≤ d)
    (none : ¬ds1347_pair G s t) :
    h=1 ∧ s=2*t-1 ∧ q=s ∧ ∀ y∈ds1347_N Gᶜ u,
      (ds1347_N G y).card=e ∧ (ds1347_N G y ∩ ds1347_N Gᶜ u).card=t-2 := by
  classical
  let X := ds1347_N G u
  let Y := ds1347_N Gᶜ u
  have xc : X.card=d := uc
  have yc : Y.card=e := by have := ds1347_deg_add G u;dsimp [Y];omega
  have lower (y : V) (hy : y∈Y) : q-t+1 ≤ (ds1347_N G y ∩ X).card := by
    have := ds1347_lower_x_of_y G hy none uc (by omega) (by omega : t ≤ e) (ds1347_min_degree G order cap y).1
    dsimp [X];omega
  have upper (x : V) (hx : x∈X) : (ds1347_N G x ∩ Y).card ≤ t-h := by
    have ux := (ds1347_mem ..).mp hx
    have xu : u∈ds1347_N G x := (ds1347_mem ..).mpr ux.symm
    have a := Finset.card_erase_add_one hx
    have b := Finset.card_erase_add_one xu
    have minD := (ds1347_min_degree G order cap x).1
    change ((ds1347_N G u).erase x).card+1=(ds1347_N G u).card at a
    have cut := ds1347_cut_bound G none ux.ne (by omega) (by omega)
    dsimp [Y];omega
  have a := Finset.card_nsmul_le_sum Y (fun y => (ds1347_N G y ∩ X).card) (q-t+1) lower
  have b := Finset.sum_le_card_nsmul X (fun x => (ds1347_N G x ∩ Y).card) (t-h) upper
  rw [ds1347_cut_flip G X Y] at b
  simp only [nsmul_eq_mul,xc,yc,Nat.cast_id] at a b
  obtain ⟨h1,q1,s1⟩ := ds1347_equal_cut_arith ht qs qt de qe hp small (a.trans b)
  refine ⟨h1,s1,q1,?_⟩
  have d1 : d=2*t := by omega
  have e1 : e=2*(t-1) := by omega
  have q2 : q-t+1=t := by omega
  have bnd : d*(t-h)=e*(q-t+1) := by rw [h1,d1,e1,q2];ring
  rw [bnd] at b
  intro y hy
  have cross : (ds1347_N G y ∩ X).card=q-t+1 := by
    apply le_antisymm _ (lower y hy)
    by_contra! bigger
    have lt := Finset.sum_lt_sum lower ⟨y,hy,bigger⟩
    simp only [Finset.sum_const,nsmul_eq_mul,yc,Nat.cast_id] at lt
    omega
  have minD := (ds1347_min_degree G order cap y).1
  have cut := ds1347_low_y G hy none (by omega) (by omega)
  have sep := ds1347_row_split G u y
  have uy : u∉ds1347_N G y := fun m => ((ds1347_mem ..).mp hy).2 ((ds1347_mem ..).mp m).symm
  rw [Finset.erase_eq_of_notMem uy] at sep
  dsimp [X] at cross
  omega

private theorem ds1347_mid {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    {s t d e q h : ℕ} (ht : 3 ≤ t) (qs : s ≤ q) (qt : 2*t-1 ≤ q) (de : d=s+h) (qe : q=e+h)
    (hp : 1 ≤ h) (small : h<t) (room : t+1 ≤ e) (u : V) (uc : (ds1347_N G u).card=d)
    (order : Fintype.card V=d+e+1) (cap : ∀ x, (ds1347_N G x).card ≤ d ∧ (ds1347_N Gᶜ x).card ≤ d)
    (red : ¬ds1347_pair G s t) (blue : ¬ds1347_pair Gᶜ s t) : False := by
  classical
  obtain ⟨h1,s1,q1,prof⟩ := ds1347_profile G ht qs qt de qe hp small room u uc order cap red
  have yc : (ds1347_N Gᶜ u).card=e := by have := ds1347_deg_add G u;omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<(ds1347_N Gᶜ u).card by omega)
  obtain ⟨yd,internal⟩ := prof y hy
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<(ds1347_N G y ∩ ds1347_N Gᶜ u).card by omega)
  obtain ⟨yz,uz⟩ := Finset.mem_inter.mp hz
  have zb := (prof z uz).1
  have ym : (ds1347_N Gᶜ y).card=d := by have := ds1347_deg_add G y;omega
  have alt := (ds1347_profile Gᶜ ht qs qt de qe hp small room y ym order
    (fun v => by simpa using (cap v).symm) blue).2.2.2 z (by simpa using yz)
  have := ds1347_deg_add G z
  omega

private theorem ds1347_cliqueY {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    {s t d : ℕ} (ht : 3 ≤ t) (de : d=s+t-1) (order : Fintype.card V=d+t+1)
    (cap : ∀ x, (ds1347_N G x).card ≤ d ∧ (ds1347_N Gᶜ x).card ≤ d)
    (none : ¬ds1347_pair G s t) (u : V) (uc : (ds1347_N G u).card=d) :
    ∀ y∈ds1347_N Gᶜ u, ds1347_N G y ∩ ds1347_N Gᶜ u=∅ := by
  intro y hy
  have bound := ds1347_low_y G hy none (by omega) (ds1347_min_degree G order cap y).1
  apply Finset.card_eq_zero.mp
  omega

private theorem ds1347_penultimate {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    {s t d : ℕ} (ht : 3 ≤ t) (small : s ≤ 2*t-1) (de : d=s+t-1) (order : Fintype.card V=d+t+1)
    (cap : ∀ x, (ds1347_N G x).card ≤ d ∧ (ds1347_N Gᶜ x).card ≤ d)
    (red : ¬ds1347_pair G s t) (blue : ¬ds1347_pair Gᶜ s t) (u : V) (uc : (ds1347_N G u).card=d) : False := by
  classical
  let X := ds1347_N G u
  let Y := ds1347_N Gᶜ u
  have xc : X.card=d := uc
  have yc : Y.card=t := by have := ds1347_deg_add G u;dsimp [Y];omega
  have clique := ds1347_cliqueY G ht de order cap red u uc
  have upper (x : V) (hx : x∈X) : (ds1347_N G x ∩ Y).card ≤ 1 := by
    by_contra! high
    have ex := (ds1347_mem ..).mp hx
    have xu : u∈ds1347_N G x := (ds1347_mem ..).mpr ex.symm
    have l := Finset.card_erase_add_one hx
    have r := Finset.card_erase_add_one xu
    change ((ds1347_N G u).erase x).card+1=(ds1347_N G u).card at l
    have low : (ds1347_N G x).card ≤ t := by
      by_contra! big
      have bound := ds1347_cut_bound G red ex.ne (by omega) (by omega)
      dsimp [Y] at high;omega
    have minD := (ds1347_min_degree G order cap x).1
    have xmax : (ds1347_N Gᶜ x).card=d := by have := ds1347_deg_add G x;omega
    obtain ⟨y,hy,z,hz,yz⟩ := Finset.one_lt_card.mp high
    obtain ⟨xy,uy⟩ := Finset.mem_inter.mp hy
    obtain ⟨xz,uz⟩ := Finset.mem_inter.mp hz
    have non : ¬G.Adj y z := by
      intro e
      have mem := Finset.mem_inter.mpr ⟨(ds1347_mem ..).mpr e,uz⟩
      exact Finset.notMem_empty z (clique y uy ▸ mem)
    have blueEdge : Gᶜ.Adj y z := ⟨yz,non⟩
    have cli := ds1347_cliqueY Gᶜ ht de order (fun v => by simpa using (cap v).symm) blue x xmax
    have eq := cli y (by simpa using xy)
    have bad : z∈ds1347_N Gᶜ y ∩ ds1347_N Gᶜᶜ x :=
      Finset.mem_inter.mpr ⟨(ds1347_mem ..).mpr blueEdge,by simpa using xz⟩
    rw [eq] at bad
    exact Finset.notMem_empty z bad
  have lower (y : V) (hy : y∈Y) : t ≤ (ds1347_N G y ∩ X).card := by
    have spl := ds1347_row_split G u y
    have uy : u∉ds1347_N G y := fun m => ((ds1347_mem ..).mp hy).2 ((ds1347_mem ..).mp m).symm
    rw [clique y hy,Finset.card_empty,Nat.add_zero,Finset.erase_eq_of_notMem uy] at spl
    exact spl ▸ (ds1347_min_degree G order cap y).1
  have a := Finset.card_nsmul_le_sum Y (fun y => (ds1347_N G y ∩ X).card) t lower
  have b := Finset.sum_le_card_nsmul X (fun x => (ds1347_N G x ∩ Y).card) 1 upper
  rw [ds1347_cut_flip G X Y] at b
  simp only [nsmul_eq_mul,xc,yc,Nat.cast_id,Nat.mul_one] at a b
  have big := Nat.mul_le_mul_right t ht
  omega

private theorem ds1347_lowest {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    {s t d e : ℕ} (ht : 3 ≤ t) (de : d=s+t) (et : e+1=t) (order : Fintype.card V=d+e+1)
    (cap : ∀ x, (ds1347_N G x).card ≤ d ∧ (ds1347_N Gᶜ x).card ≤ d)
    (none : ¬ds1347_pair G s t) (u : V) (uc : (ds1347_N G u).card=d) {y : V} (hy : y∈ds1347_N Gᶜ u) :
    (ds1347_N G y).card=e ∧ (ds1347_N Gᶜ y).card=d := by
  have low : (ds1347_N G y).card<t := by
    by_contra! large
    have := ds1347_low_y G hy none (by omega) large
    omega
  have lim := (ds1347_min_degree G order cap y).1
  have eq := ds1347_deg_add G y
  omega

private theorem ds1347_terminal {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    {s t d e : ℕ} (ht : 3 ≤ t) (st : t ≤ s) (de : d=s+t) (et : e+1=t) (order : Fintype.card V=d+e+1)
    (cap : ∀ x, (ds1347_N G x).card ≤ d ∧ (ds1347_N Gᶜ x).card ≤ d)
    (red : ¬ds1347_pair G s t) (blue : ¬ds1347_pair Gᶜ s t) (u : V) (uc : (ds1347_N G u).card=d) : False := by
  classical
  have yc : (ds1347_N Gᶜ u).card=e := by have := ds1347_deg_add G u;omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<(ds1347_N Gᶜ u).card by omega)
  obtain ⟨yr,yb⟩ := ds1347_lowest G ht de et order cap red u uc hy
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<(ds1347_N G y).card by omega)
  have ym := (ds1347_mem ..).mp hy
  have zy := ((ds1347_mem ..).mp hz).symm
  have uz : u≠z := fun eq => ym.2 (eq ▸ zy)
  have zpair := ds1347_lowest Gᶜ ht de et order (fun v => by simpa using (cap v).symm) blue y yb (y:=z) (by simpa using hz)
  have zmax : (ds1347_N G z).card=d := by simpa using zpair.2
  have l := Finset.pred_card_le_card_erase (s:=ds1347_N G u) (a:=z)
  have r := Finset.pred_card_le_card_erase (s:=ds1347_N G z) (a:=u)
  have bound := ds1347_cut_bound G red uz (by omega) (by omega)
  have more := Finset.card_pos.mpr (⟨y,Finset.mem_inter.mpr ⟨(ds1347_mem ..).mpr zy,hy⟩⟩ :
    (ds1347_N G z ∩ ds1347_N Gᶜ u).Nonempty)
  omega

private theorem ds1347_oriented {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    {s t : ℕ} (ht : 3 ≤ t) (st : t ≤ s) (sz : s+2*t ≤ Fintype.card V) (dbl : 2*s+1 ≤ Fintype.card V)
    (u : V) (cap : ∀ x, (ds1347_N G x).card ≤ (ds1347_N G u).card ∧ (ds1347_N Gᶜ x).card ≤ (ds1347_N G u).card) :
    ds1347_pair G s t ∨ ds1347_pair Gᶜ s t := by
  classical
  by_contra absent
  have red : ¬ds1347_pair G s t := fun h => absent (Or.inl h)
  have blue : ¬ds1347_pair Gᶜ s t := fun h => absent (Or.inr h)
  let d := (ds1347_N G u).card
  let e := (ds1347_N Gᶜ u).card
  have order : Fintype.card V=d+e+1 := (ds1347_deg_add G u).symm
  have ed : e ≤ d := (cap u).2
  let h := d-s
  let q := e+h
  have de : d=s+h := by dsimp [h];omega
  have qe : q=e+h := rfl
  have qs : s ≤ q := by omega
  have qt : 2*t-1 ≤ q := by omega
  by_cases z : h=0
  · have ds : (ds1347_N G u).card=s := by change d=s;omega
    exact ds1347_regular G ht sz dbl u (fun x => by simpa [ds] using cap x) red blue
  by_cases hi : s+t+1 ≤ d
  · exact blue (ds1347_high G ht st sz u hi red)
  by_cases room : t+1 ≤ e
  · by_cases lt : h<t
    · exact ds1347_mid G ht qs qt de qe (by omega) lt room u rfl order cap red blue
    · obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<(ds1347_N Gᶜ u).card from (by change 0<e;omega))
      have minD := (ds1347_min_degree G order cap y).1
      have impossible := ds1347_low_y G hy red (by change s ≤ d;omega) (by omega)
      change d+_ < s+t at impossible
      omega
  by_cases last : h=t
  · by_cases more : t ≤ e
    · obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<(ds1347_N Gᶜ u).card from (by change 0<e;omega))
      have minD := (ds1347_min_degree G order cap y).1
      have impossible := ds1347_low_y G hy red (by change s ≤ d;omega) (more.trans minD)
      change d+_ < s+t at impossible
      omega
    · exact ds1347_terminal G ht st (by omega) (by omega) order cap red blue u rfl
  · have et : e=t := by omega
    exact ds1347_penultimate G ht (by omega) (by omega) (by omega) cap red blue u rfl

private theorem ds1347_star_forest {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    {s t : ℕ} (ht : 3 ≤ t) (st : t ≤ s) (sz : s+2*t ≤ Fintype.card V) (dbl : 2*s+1 ≤ Fintype.card V) :
    ds1347_pair G s t ∨ ds1347_pair Gᶜ s t := by
  classical
  have n : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let f := fun x => max (ds1347_N G x).card (ds1347_N Gᶜ x).card
  obtain ⟨u,_,hi⟩ := Finset.univ.exists_max_image f (Finset.univ_nonempty_iff.mpr n)
  have cap (x : V) : (ds1347_N G x).card ≤ f u ∧ (ds1347_N Gᶜ x).card ≤ f u :=
    ⟨(le_max_left ..).trans (hi x (Finset.mem_univ _)),(le_max_right ..).trans (hi x (Finset.mem_univ _))⟩
  by_cases red : (ds1347_N Gᶜ u).card ≤ (ds1347_N G u).card
  · have c : f u=(ds1347_N G u).card := max_eq_left red
    exact ds1347_oriented G ht st sz dbl u (fun x => by simpa [c] using cap x)
  · have c : f u=(ds1347_N Gᶜ u).card := max_eq_right (le_of_lt (lt_of_not_ge red))
    simpa using (ds1347_oriented Gᶜ ht st sz dbl u (fun x => by simpa [c] using (cap x).symm)).symm

private theorem ds1347_pair_comm {V : Type*} (G : SimpleGraph V) {s t : ℕ} (p : ds1347_pair G s t) : ds1347_pair G t s := by
  obtain ⟨u,v,A,B,ne,dis,ua,ub,va,vb,ac,bc,adjA,adjB⟩ := p
  exact ⟨v,u,B,A,ne.symm,dis.symm,vb,va,ub,ua,bc,ac,adjB,adjA⟩

private theorem ds1347_local_monochromatic_two_disjoint_stars_upper_of_three_leaves (N s t : ℕ) (hs : 3 ≤ s) (ht : 3 ≤ t)
    (bound : max (2*max s t+1) (max s t+2*min s t) ≤ N) (G : SimpleGraph (Fin N)) :
    let pair := fun (K : SimpleGraph (Fin N)) =>
      ∃ (u v : Fin N) (A B : Finset (Fin N)), u≠v ∧ Disjoint A B ∧ u∉A ∧ u∉B ∧ v∉A ∧ v∉B ∧
        A.card=s ∧ B.card=t ∧ (∀ a∈A, K.Adj u a) ∧ ∀ b∈B, K.Adj v b
    pair G ∨ pair Gᶜ := by
  classical
  change ds1347_pair G s t ∨ ds1347_pair Gᶜ s t
  rcases le_total t s with st|ts
  · apply ds1347_star_forest G ht st <;> rw [Fintype.card_fin] <;> omega
  · have h := ds1347_star_forest G hs ts (by rw [Fintype.card_fin];omega) (by rw [Fintype.card_fin];omega)
    exact h.imp (ds1347_pair_comm G) (ds1347_pair_comm Gᶜ)

open SimpleGraph Classical
open scoped BigOperators
set_option maxHeartbeats 800000

private def ds1347_four_pair {V : Type*} (G : SimpleGraph V) (s t : ℕ) : Prop :=
  ∃ (u v : V) (A B : Finset V), u≠v ∧ Disjoint A B ∧ u∉A ∧ u∉B ∧ v∉A ∧ v∉B ∧
    A.card=s ∧ B.card=t ∧ (∀ a∈A, G.Adj u a) ∧ ∀ b∈B, G.Adj v b

private theorem ds1347_four_copy {V : Type*} [DecidableEq V] (G : SimpleGraph V) {n m : ℕ}
    (u a b v : V) (nu : [u,a,b,v].Nodup) (ua : G.Adj u a) (ab : G.Adj a b) (bv : G.Adj b v)
    (L R : Finset V) (szL : n ≤ L.card) (szR : m ≤ R.card) (dis : Disjoint L R)
    (l : ∀ z∈L, z∉[u,a,b,v] ∧ G.Adj u z) (r : ∀ z∈R, z∉[u,a,b,v] ∧ G.Adj v z) :
    (even_linked_double_star 2 n m).IsContained G := by
  let P : Fin (2*2) ↪ V := ⟨[u,a,b,v].get,List.nodup_iff_injective_get.mp nu⟩
  have outside (z : V) (hz : z∉[u,a,b,v]) : z∉Set.range P := by
    rintro ⟨i,rfl⟩
    exact hz (List.get_mem _ _)
  apply even_linked_double_star_leaves_on_spine G 2 n m (by decide) P _ L R szL szR
    (by rw [Finset.card_union_of_disjoint dis];omega) (fun z hz => ⟨outside z (l z hz).1,(l z hz).2⟩)
    (fun z hz => ⟨outside z (r z hz).1,(r z hz).2⟩)
  intro i j eq
  fin_cases i <;> fin_cases j <;> first | exact ua | exact ab | exact bv | contradiction | norm_num at eq

private theorem ds1347_four_extend {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    (n m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (size : n+2*m+5 ≤ Fintype.card V)
    (stars : ds1347_four_pair G (n+1) (m+2)) :
    (even_linked_double_star 2 n m).IsContained G ∨ (even_linked_double_star 2 n m).IsContained Gᶜ := by
  classical
  obtain ⟨u,v,A,B,uv,dis,uA,uB,vA,vB,ac,bc,ua,vb⟩ := stars
  have splitAB := Finset.disjoint_left.mp dis
  have splitBA := Finset.disjoint_left.mp dis.symm
  by_cases red : ∃ a∈A, ∃ b∈B, G.Adj a b
  · obtain ⟨a,ha,b,hb,ab⟩ := red
    left
    refine ds1347_four_copy G u a b v ?_ (ua _ ha) ab (vb _ hb).symm (A.erase a) (B.erase b)
      (by rw [Finset.card_erase_of_mem ha];omega) (by rw [Finset.card_erase_of_mem hb];omega)
      (dis.mono (Finset.erase_subset ..) (Finset.erase_subset ..)) ?_ ?_
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
      grind
    · intro z hz
      obtain ⟨ne,hz⟩ := Finset.mem_erase.mp hz
      refine ⟨?_,ua _ hz⟩;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
    · intro z hz
      obtain ⟨ne,hz⟩ := Finset.mem_erase.mp hz
      refine ⟨?_,vb _ hz⟩;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
  have blue (a) (ha : a∈A) (b) (hb : b∈B) : Gᶜ.Adj a b :=
    ⟨fun e => by subst b; exact splitAB ha hb,fun h => red ⟨a,ha,b,hb,h⟩⟩
  let W := (insert u (insert v (A∪B)))ᶜ
  have wmem (w : V) : w∈W ↔ w≠u ∧ w≠v ∧ w∉A ∧ w∉B := by simp [W]
  have wc : m ≤ W.card := by
    have h := Finset.card_compl_add_card (insert u (insert v (A∪B)))
    rw [Finset.card_insert_of_notMem (by simp [uv,uA,uB]),Finset.card_insert_of_notMem (by simp [vA,vB]),Finset.card_union_of_disjoint dis] at h
    change m ≤ (insert u (insert v (A∪B)))ᶜ.card
    omega
  by_cases ext : ∃ b∈B, ∃ w∈insert u W, Gᶜ.Adj b w
  · right
    obtain ⟨b,hb,w,hw,bw⟩ := ext
    have wa : w∉A := by rcases Finset.mem_insert.mp hw with rfl|h; exact uA; exact ((wmem _).mp h).2.2.1
    have wb : w∉B := by rcases Finset.mem_insert.mp hw with rfl|h; exact uB; exact ((wmem _).mp h).2.2.2
    obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0<(B.erase b).card by rw [Finset.card_erase_of_mem hb];omega)
    obtain ⟨cb,hc⟩ := Finset.mem_erase.mp hc
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<A.card by omega)
    obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0<(A.erase a).card by rw [Finset.card_erase_of_mem ha];omega)
    obtain ⟨da,hd⟩ := Finset.mem_erase.mp hd
    let L := insert w ((A.erase a).erase d)
    let R := (B.erase b).erase c
    have lm (x) : x∈L ↔ x=w ∨ x≠d ∧ x≠a ∧ x∈A := by simp [L,and_assoc]
    have rm (x) : x∈R ↔ x≠c ∧ x≠b ∧ x∈B := by simp [R,and_assoc]
    refine ds1347_four_copy Gᶜ b a c d ?_ (blue _ ha _ hb).symm (blue _ ha _ hc) (blue _ hd _ hc).symm L R ?_ ?_ ?_ ?_ ?_
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true];grind
    · dsimp only [L];rw [Finset.card_insert_of_notMem (by simp [wa]),Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨da,hd⟩),Finset.card_erase_of_mem ha];omega
    · dsimp only [R];rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨cb,hc⟩),Finset.card_erase_of_mem hb];omega
    · apply Finset.disjoint_left.mpr
      intro x hx hy; have := (lm x).mp hx;have := (rm x).mp hy;grind
    · intro x hx
      rcases (lm x).mp hx with rfl|⟨cd,ca,xa⟩
      · refine ⟨?_,bw⟩;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
      · refine ⟨?_,(blue _ xa _ hb).symm⟩;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
    · intro x hx
      obtain ⟨xc,xb,xB⟩ := (rm x).mp hx
      refine ⟨?_,blue _ hd _ xB⟩;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
  have all (b) (hb : b∈B) (w) (hw : w∈insert u W) : G.Adj b w := by
    have notmem : w∉B := by rcases Finset.mem_insert.mp hw with rfl|wh;exact uB;exact ((wmem _).mp wh).2.2.2
    by_contra neg
    exact ext ⟨b,hb,w,hw,(show Gᶜ.Adj b w from ⟨fun e => by subst w; exact notmem hb,neg⟩)⟩
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<B.card by omega)
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0<(B.erase b).card by rw [Finset.card_erase_of_mem hb];omega)
  obtain ⟨cb,hc⟩ := Finset.mem_erase.mp hc
  left
  refine ds1347_four_copy G u c v b ?_ (all _ hc u (Finset.mem_insert_self ..)).symm (vb _ hc).symm (vb _ hb) A W (by omega) wc ?_ ?_ ?_
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true];grind
  · apply Finset.disjoint_left.mpr;intro x hx hw;exact ((wmem _).mp hw).2.2.1 hx
  · intro x hx
    refine ⟨?_,ua _ hx⟩; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
  · intro x hx
    have bounds := (wmem _).mp hx
    refine ⟨?_,all _ hb _ (Finset.mem_insert_of_mem hx)⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind


private theorem ds1347_local_even_linked_double_star_four_spine_from_disjoint_stars
    (forest : ∀ (N s t : ℕ), 3 ≤ s → 3 ≤ t →
      max (2*max s t+1) (max (max s t+2*min s t) (s+t+3)) ≤ N →
      ∀ G : SimpleGraph (Fin N),
      let pair := fun (K : SimpleGraph (Fin N)) =>
        ∃ (u v : Fin N) (A B : Finset (Fin N)), u≠v ∧ Disjoint A B ∧ u∉A ∧ u∉B ∧ v∉A ∧ v∉B ∧
          A.card=s ∧ B.card=t ∧ (∀ a∈A, K.Adj u a) ∧ ∀ b∈B, K.Adj v b
      pair G ∨ pair Gᶜ)
    (n m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    simple_graph_ramsey_number (even_linked_double_star 2 n m) (even_linked_double_star 2 n m) =
      max (2*n+3) (n+2*m+5) := by
  classical
  apply le_antisymm
  · let N := max (2*n+3) (n+2*m+5)
    change simple_graph_ramsey_number _ _ ≤ N
    apply Nat.sInf_le
    refine ⟨by dsimp [N];omega,?_⟩
    intro G
    specialize forest N (n+1) (m+2) (by omega) (by omega) (by dsimp [N];omega) G
    have size : n+2*m+5 ≤ Fintype.card (Fin N) := by rw [Fintype.card_fin];exact le_max_right .. 
    rcases forest with stars|stars
    · exact ds1347_four_extend G n m hm hmn size stars
    · simpa using (ds1347_four_extend Gᶜ n m hm hmn size stars).symm
  · have low := even_linked_double_star_ramsey_number_ge 2 n m hmn (by decide)
    omega

private theorem ds1347_local_even_linked_double_star_four_vertex_spine_ramsey_formula (n m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    simple_graph_ramsey_number (even_linked_double_star 2 n m) (even_linked_double_star 2 n m) =
      max (2*n+3) (n+2*m+5) := by
  apply ds1347_local_even_linked_double_star_four_spine_from_disjoint_stars _ n m hm hmn
  intro N s t hs ht h G
  exact ds1347_local_monochromatic_two_disjoint_stars_upper_of_three_leaves N s t hs ht (by omega) G

open SimpleGraph Classical
open scoped BigOperators
set_option maxHeartbeats 800000

private theorem ds1347_list_copy {V : Type*} [DecidableEq V] (G : SimpleGraph V) (p n m : ℕ)
    (hk : 0 < p) (P : List V) (plen : P.length=2*p) (pn : P.Nodup) (path : P.IsChain G.Adj)
    (u z : V) (first : P.head?=some u) (last : P.getLast?=some z)
    (L R : Finset V) (ln : n ≤ L.card) (rm : m ≤ R.card) (lr : Disjoint L R)
    (leaves : ∀ x∈L, x∉P ∧ G.Adj u x) (ends : ∀ x∈R, x∉P ∧ G.Adj z x) :
    (even_linked_double_star p n m).IsContained G := by
  let e : Fin (2*p) ↪ V := ⟨fun i => P.get ⟨i.val,by omega⟩,fun i j h =>
    Fin.ext (congrArg (fun z : Fin P.length => z.val) (pn.injective_get h))⟩
  have ed i j (hij : i.val+1=j.val) : G.Adj (e i) (e j) := by
    have he := List.isChain_iff_getElem.mp path i.val (by omega)
    change G.Adj P[i.val] P[j.val]; simpa only [hij] using he
  have h0 : e ⟨0,by omega⟩=u := by
    cases P with
    | nil => simp at first
    | cons v l => exact Option.some.inj first
  have pne : P≠[] := by rintro rfl; simp at first
  have h1 : e ⟨2*p-1,by omega⟩=z := by
    rw [List.getLast?_eq_getLast_of_ne_nil pne] at last
    have he : (⟨2*p-1,by omega⟩ : Fin P.length)=⟨P.length-1,by omega⟩ := Fin.ext (by dsimp; omega)
    change P.get _=z; rw [he]; simpa only [List.getLast_eq_getElem, List.get_eq_getElem] using Option.some.inj last
  apply even_linked_double_star_leaves_on_spine G p n m hk e ed L R ln rm
    (by rw [Finset.card_union_of_disjoint lr]; omega)
  · intro x hx
    refine ⟨?_,h0 ▸ (leaves _ hx).2⟩; rintro ⟨i,rfl⟩; exact (leaves _ hx).1 (List.get_mem ..)
  · intro x hx
    refine ⟨?_,h1 ▸ (ends _ hx).2⟩; rintro ⟨i,rfl⟩; exact (ends _ hx).1 (List.get_mem ..)




private structure ds1347_scene {V : Type*} [DecidableEq V] (G : SimpleGraph V) (n m : ℕ) where
  u : V
  v : V
  A : Finset V
  B : Finset V
  W : Finset V
  tag : V → ℕ
  ta : ∀ x∈A, tag x=0
  tb : ∀ x∈B, tag x=1
  tw : ∀ x∈W, tag x=2
  tu : tag u=3
  tv : tag v=4
  ac : A.card=n+2
  bc : B.card=m+3
  wc : m+1 ≤ W.card
  wl : n ≤ W.card+m+2
  hm : 2 ≤ m
  hn : m ≤ n
  au : ∀ x∈A, G.Adj u x
  bv : ∀ x∈B, G.Adj v x
  noR : ¬(even_linked_double_star 3 n m).IsContained G
  noB : ¬(even_linked_double_star 3 n m).IsContained Gᶜ

private theorem ds1347_pick {V : Type*} [DecidableEq V] (S : Finset V) (L : List V)
    (h : L.length<S.card) : ∃ x∈S, x∉L := by
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty_of_card_lt_card ((List.toFinset_card_le (l:=L)).trans_lt h)
  obtain ⟨hs,hl⟩ := Finset.mem_sdiff.mp hx
  exact ⟨x,hs,fun h => hl (List.mem_toFinset.mpr h)⟩

private theorem ds1347_room {V : Type*} [DecidableEq V] (S : Finset V) (L : List V) (n : ℕ)
    (h : n+L.length ≤ S.card) : n ≤ (S\L.toFinset).card := by
  rw [Finset.card_sdiff]
  have hi := Finset.card_le_card (Finset.inter_subset_left : L.toFinset∩S ⊆ L.toFinset)
  have := List.toFinset_card_le (l:=L)
  omega

private theorem ds1347_six_copy {V : Type*} [DecidableEq V] (G : SimpleGraph V) (n m : ℕ)
    (a b c d e f : V) (L R : Finset V) (D E : List V)
    (nd : [a,b,c,d,e,f].Nodup) (ch : [a,b,c,d,e,f].IsChain G.Adj)
    (sc : n+D.length ≤ L.card) (tc : m+E.length ≤ R.card) (dis : Disjoint L R)
    (left : ∀ x∈L, x∉D → x∉[a,b,c,d,e,f] ∧ G.Adj a x)
    (right : ∀ x∈R, x∉E → x∉[a,b,c,d,e,f] ∧ G.Adj f x) : (even_linked_double_star 3 n m).IsContained G := by
  apply ds1347_list_copy G 3 n m (by decide) [a,b,c,d,e,f] rfl nd ch a f rfl rfl
    (L\D.toFinset) (R\E.toFinset) (ds1347_room _ _ _ sc) (ds1347_room _ _ _ tc)
    (dis.mono Finset.sdiff_subset Finset.sdiff_subset)
  · intro x hx;obtain ⟨hl,hd⟩ := Finset.mem_sdiff.mp hx
    exact left x hl (fun h => hd (List.mem_toFinset.mpr h))
  · intro x hx;obtain ⟨hr,he⟩ := Finset.mem_sdiff.mp hx
    exact right x hr (fun h => he (List.mem_toFinset.mpr h))

private theorem ds1347_alt_p4 {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (ac : 3 ≤ A.card) (bc : 3 ≤ B.card)
    (nored : ∀ a∈A, ∀ c∈A, a≠c → ∀ b∈B, ∀ d∈B, b≠d → G.Adj a b → G.Adj c b → ¬G.Adj c d)
    (apart : Disjoint A B) :
    ∃ a∈A, ∃ c∈A, a≠c ∧ ∃ b∈B, ∃ d∈B, b≠d ∧ Gᶜ.Adj a b ∧ Gᶜ.Adj c b ∧ Gᶜ.Adj c d := by
  classical
  obtain ⟨x,hx,_⟩ := ds1347_pick A [] (by simp only [List.length_nil,List.length_cons];omega)
  obtain ⟨y,hy,yx⟩ := ds1347_pick A [x] (by simp only [List.length_nil,List.length_cons];omega)
  obtain ⟨z,hz,zxy⟩ := ds1347_pick A [x,y] (by simp only [List.length_nil,List.length_cons];omega)
  obtain ⟨b,hb,_⟩ := ds1347_pick B [] (by simp only [List.length_nil,List.length_cons];omega)
  obtain ⟨d,hd,db⟩ := ds1347_pick B [b] (by simp only [List.length_nil,List.length_cons];omega)
  obtain ⟨e,he,ebd⟩ := ds1347_pick B [b,d] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at yx zxy db ebd
  have sep := Finset.disjoint_left.mp apart
  have color (a) (ha : a∈A) (b) (hb : b∈B) : G.Adj a b ∨ Gᶜ.Adj a b :=
    (Classical.em _).imp_right (fun no => ⟨fun eq => by subst b;exact sep ha hb,no⟩)
  by_contra absent
  have no : ∀ a∈A, ∀ c∈A, a≠c → ∀ b∈B, ∀ d∈B, b≠d → Gᶜ.Adj a b → Gᶜ.Adj c b → ¬Gᶜ.Adj c d :=
    fun a ha c hc ac b hb d hd bd ab cb cd => absent ⟨a,ha,c,hc,ac,b,hb,d,hd,bd,ab,cb,cd⟩
  have row (b d : V) (hb : b∈B) (hd : d∈B) (bd : b≠d) : ¬(G.Adj x b ↔ G.Adj x d) := by
    intro same
    have force (K : SimpleGraph V)
        (ban : ∀ a∈A, ∀ c∈A, a≠c → ∀ b∈B, ∀ d∈B, b≠d → K.Adj a b → K.Adj c b → ¬K.Adj c d)
        (xb : K.Adj x b) (xd : K.Adj x d) (a) (ha : a∈A) (ax : a≠x) :
        ¬K.Adj a b ∧ ¬K.Adj a d :=
      ⟨fun ab => ban a ha x hx ax b hb d hd bd ab xb xd,fun ad => ban a ha x hx ax d hd b hb bd.symm ad xd xb⟩
    by_cases xb : G.Adj x b
    · obtain ⟨nyb,nyd⟩ := force G nored xb (same.mp xb) y hy yx
      obtain ⟨nzb,nzd⟩ := force G nored xb (same.mp xb) z hz zxy.1
      exact no z hz y hy zxy.2 b hb d hd bd ((color z hz b hb).resolve_left nzb)
        ((color y hy b hb).resolve_left nyb) ((color y hy d hd).resolve_left nyd)
    · have blue : ∀ a∈A, ∀ c∈A, a≠c → ∀ b∈B, ∀ d∈B, b≠d → Gᶜ.Adj a b → Gᶜ.Adj c b → ¬Gᶜ.Adj c d := no
      have hxb := (color x hx b hb).resolve_left xb
      have hxd := (color x hx d hd).resolve_left (fun h => xb (same.mpr h))
      obtain ⟨nyb,nyd⟩ := force Gᶜ blue hxb hxd y hy yx
      obtain ⟨nzb,nzd⟩ := force Gᶜ blue hxb hxd z hz zxy.1
      exact nored z hz y hy zxy.2 b hb d hd bd ((color z hz b hb).resolve_right nzb)
        ((color y hy b hb).resolve_right nyb) ((color y hy d hd).resolve_right nyd)
  have h₁ := row b d hb hd (Ne.symm db)
  have h₂ := row b e hb he (Ne.symm ebd.1)
  have h₃ := row d e hd he (Ne.symm ebd.2)
  tauto

private theorem ds1347_red_p4 {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n m : ℕ}
    (s : ds1347_scene G n m) (a c b d : V) (ha : a∈s.A) (hc : c∈s.A) (hb : b∈s.B) (hd : d∈s.B)
    (acx : a≠c) (bdx : b≠d) (ab : G.Adj a b) (cb : G.Adj c b) (cd : G.Adj c d) :
    False := by
  classical
  have ta := s.ta
  have tb := s.tb
  have tw := s.tw
  have tu := s.tu
  have tv := s.tv
  have ac := s.ac
  have bc := s.bc
  have wc := s.wc
  have hm := s.hm
  have hn := s.hn
  have au := s.au
  have bv := s.bv
  have rs {x y : V} (h : G.Adj x y) := h.symm
  have bs {x y : V} (h : Gᶜ.Adj x y) := h.symm
  apply s.noR
  apply ds1347_six_copy G n m s.u a b c d s.v s.A s.B [a,c] [b,d]
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
  · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
  · simp only [List.length_cons,List.length_nil];omega
  · simp only [List.length_cons,List.length_nil];omega
  · apply Finset.disjoint_left.mpr;intro zL h h'; grind
  · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
private theorem ds1347_red_internal {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n m : ℕ}
    (s : ds1347_scene G n m) (a a' b b' : V) (ha : a∈s.A) (hc : a'∈s.A) (hb : b∈s.B) (hd : b'∈s.B)
    (aa : G.Adj a a') (ab : G.Adj a b) (bb : G.Adj b b') :
    False := by
  classical
  have ta := s.ta
  have tb := s.tb
  have tw := s.tw
  have tu := s.tu
  have tv := s.tv
  have ac := s.ac
  have bc := s.bc
  have wc := s.wc
  have hm := s.hm
  have hn := s.hn
  have au := s.au
  have bv := s.bv
  have rs {x y : V} (h : G.Adj x y) := h.symm
  have bs {x y : V} (h : Gᶜ.Adj x y) := h.symm
  have nea := aa.ne
  have neb := bb.ne
  apply s.noR
  apply ds1347_six_copy G n m s.u a' a b b' s.v s.A s.B [a,a'] [b,b']
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
  · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
  · simp only [List.length_cons,List.length_nil];omega
  · simp only [List.length_cons,List.length_nil];omega
  · apply Finset.disjoint_left.mpr;intro zL h h'; grind
  · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
private theorem ds1347_cross_blue {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n m : ℕ}
    (s : ds1347_scene G n m) (A' B' : Finset V) (asub : A'⊆s.A) (bsub : B'⊆s.B) (a3 : 3 ≤ A'.card) (b3 : 3 ≤ B'.card) :
    ∃ a∈A', ∃ c∈A', a≠c ∧ ∃ b∈B', ∃ d∈B', b≠d ∧ Gᶜ.Adj a b ∧ Gᶜ.Adj c b ∧ Gᶜ.Adj c d := by
  classical
  have ta := s.ta
  have tb := s.tb
  have tw := s.tw
  have tu := s.tu
  have tv := s.tv
  have ac := s.ac
  have bc := s.bc
  have wc := s.wc
  have hm := s.hm
  have hn := s.hn
  have au := s.au
  have bv := s.bv
  have rs {x y : V} (h : G.Adj x y) := h.symm
  have bs {x y : V} (h : Gᶜ.Adj x y) := h.symm
  apply ds1347_alt_p4 G A' B' a3 b3
  · intro a ha c hc ac b hb d hd bd ab cb cd
    exact ds1347_red_p4 s a c b d (asub ha) (asub hc) (bsub hb) (bsub hd) ac bd ab cb cd
  · apply Finset.disjoint_left.mpr;intro x h h'
    have := ta x (asub h);have := tb x (bsub h');omega
private theorem ds1347_complete_blue {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n m : ℕ}
    (s : ds1347_scene G n m) (cross : ∀ a∈s.A, ∀ b∈s.B, Gᶜ.Adj a b) :
    False := by
  classical
  have ta := s.ta
  have tb := s.tb
  have tw := s.tw
  have tu := s.tu
  have tv := s.tv
  have ac := s.ac
  have bc := s.bc
  have wc := s.wc
  have hm := s.hm
  have hn := s.hn
  have au := s.au
  have bv := s.bv
  have rs {x y : V} (h : G.Adj x y) := h.symm
  have bs {x y : V} (h : Gᶜ.Adj x y) := h.symm
  by_cases ex : ∃ b∈s.B, ∃ w∈insert s.u s.W, Gᶜ.Adj b w
  · obtain ⟨b,hb,w,hw,bw⟩ := ex
    have sepw : w∉s.A ∧ w∉s.B := by simp only [Finset.mem_insert] at hw;grind
    obtain ⟨c,hc,dc⟩ := ds1347_pick s.B [b] (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dc
    obtain ⟨d,hd,dd⟩ := ds1347_pick s.B [b,c] (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dd
    obtain ⟨a,ha,da⟩ := ds1347_pick s.A [] (by simp only [List.length_nil,List.length_cons];omega)
    obtain ⟨f,hf,df⟩ := ds1347_pick s.A [a] (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at df
    obtain ⟨g,hg,dg⟩ := ds1347_pick s.A [a,f] (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dg
    apply s.noB
    apply ds1347_six_copy Gᶜ n m b a c f d g (insert w s.A) s.B [a,f,g] [b,c,d]
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
    · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
    · rw [Finset.card_insert_of_notMem (by grind : w∉s.A)];simp only [List.length_cons,List.length_nil];omega
    · simp only [List.length_cons,List.length_nil];omega
    · apply Finset.disjoint_left.mpr;intro zL h h'; simp only [Finset.mem_insert] at h; grind
    · intro leaf mem unused; simp only [Finset.mem_insert] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
    · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  · have all (b) (hb : b∈s.B) (w) (hw : w∈insert s.u s.W) : G.Adj b w := by
      by_contra no
      apply ex
      exact ⟨b,hb,w,hw,⟨by simp only [Finset.mem_insert] at hw;grind,no⟩⟩
    have bu (b) (hb : b∈s.B) := all b hb s.u (Finset.mem_insert_self ..)
    have bw (b) (hb : b∈s.B) (w) (hw : w∈s.W) := all b hb w (Finset.mem_insert_of_mem hw)
    obtain ⟨b,hb,db⟩ := ds1347_pick s.B [] (by simp only [List.length_nil,List.length_cons];omega)
    obtain ⟨c,hc,dc⟩ := ds1347_pick s.B [b] (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dc
    obtain ⟨d,hd,dd⟩ := ds1347_pick s.B [b,c] (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dd
    obtain ⟨w,hw,dw⟩ := ds1347_pick s.W [] (by simp only [List.length_nil,List.length_cons];omega)
    apply s.noR
    apply ds1347_six_copy G n m s.u b s.v c w d s.A s.W [] [w]
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
    · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
    · simp only [List.length_cons,List.length_nil];omega
    · simp only [List.length_cons,List.length_nil];omega
    · apply Finset.disjoint_left.mpr;intro zL h h'; grind
    · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
    · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
private theorem ds1347_one_red {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n m : ℕ}
    (s : ds1347_scene G n m)  :
    ∃ a∈s.A, ∃ b∈s.B, G.Adj a b := by
  classical
  have ta := s.ta
  have tb := s.tb
  have tw := s.tw
  have tu := s.tu
  have tv := s.tv
  have ac := s.ac
  have bc := s.bc
  have wc := s.wc
  have hm := s.hm
  have hn := s.hn
  have au := s.au
  have bv := s.bv
  have rs {x y : V} (h : G.Adj x y) := h.symm
  have bs {x y : V} (h : Gᶜ.Adj x y) := h.symm
  by_contra! no
  apply ds1347_complete_blue s
  intro a ha b hb
  exact ⟨by grind,no a ha b hb⟩
private theorem ds1347_active_blue {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n m : ℕ}
    (s : ds1347_scene G n m) (a b : V) (ha : a∈s.A) (hb : b∈s.B)
    (aedge : ∃ t∈s.A, G.Adj a t) (bedge : ∃ t∈s.B, G.Adj b t) :
    Gᶜ.Adj a b := by
  classical
  have ta := s.ta
  have tb := s.tb
  have tw := s.tw
  have tu := s.tu
  have tv := s.tv
  have ac := s.ac
  have bc := s.bc
  have wc := s.wc
  have hm := s.hm
  have hn := s.hn
  have au := s.au
  have bv := s.bv
  have rs {x y : V} (h : G.Adj x y) := h.symm
  have bs {x y : V} (h : Gᶜ.Adj x y) := h.symm
  obtain ⟨x,hx,ax⟩ := aedge
  obtain ⟨y,hy,byx⟩ := bedge
  exact ⟨by grind,fun ab => ds1347_red_internal s a x b y ha hx hb hy ax ab byx⟩
private theorem ds1347_outside_red {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n m : ℕ}
    (s : ds1347_scene G n m) (x y : V) (hx : x∈s.A) (hy : y∈s.B)
    (xi : ∀ a∈s.A, x≠a → Gᶜ.Adj x a) (yi : ∀ b∈s.B, y≠b → Gᶜ.Adj y b) :
    ∀ w∈insert s.v s.W, G.Adj x w := by
  classical
  have ta := s.ta
  have tb := s.tb
  have tw := s.tw
  have tu := s.tu
  have tv := s.tv
  have ac := s.ac
  have bc := s.bc
  have wc := s.wc
  have hm := s.hm
  have hn := s.hn
  have au := s.au
  have bv := s.bv
  have rs {x y : V} (h : G.Adj x y) := h.symm
  have bs {x y : V} (h : Gᶜ.Adj x y) := h.symm
  intro w hw
  by_contra neg
  have xw : Gᶜ.Adj x w := ⟨by simp only [Finset.mem_insert] at hw;grind,neg⟩
  have wout : w∉s.A ∧ w∉s.B := by simp only [Finset.mem_insert] at hw;grind
  obtain ⟨a,ha,c,hc,ac',b,hb,d,hd,bd,ab,cb,cd⟩ := ds1347_cross_blue s (s.A.erase x) (s.B.erase y) (Finset.erase_subset ..) (Finset.erase_subset ..) (by rw [Finset.card_erase_of_mem hx];omega) (by rw [Finset.card_erase_of_mem hy];omega)
  simp only [Finset.mem_erase] at ha hc hb hd
  apply s.noB
  apply ds1347_six_copy Gᶜ n m x a b c d y (insert w s.A) s.B [x,a,c] [y,b,d]
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
  · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
  · rw [Finset.card_insert_of_notMem (by grind : w∉s.A)];simp only [List.length_cons,List.length_nil];omega
  · simp only [List.length_cons,List.length_nil];omega
  · apply Finset.disjoint_left.mpr;intro zL h h'; simp only [Finset.mem_insert] at h; grind
  · intro leaf mem unused; simp only [Finset.mem_insert] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
private theorem ds1347_outside_active {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n m : ℕ}
    (s : ds1347_scene G n m) (x w b : V) (hx : x∈s.A) (hw : w∈s.W) (hb : b∈s.B) (xw : G.Adj x w)
    (active : ∃ t∈s.B, G.Adj b t) :
    Gᶜ.Adj w b := by
  classical
  have ta := s.ta
  have tb := s.tb
  have tw := s.tw
  have tu := s.tu
  have tv := s.tv
  have ac := s.ac
  have bc := s.bc
  have wc := s.wc
  have hm := s.hm
  have hn := s.hn
  have au := s.au
  have bv := s.bv
  have rs {x y : V} (h : G.Adj x y) := h.symm
  have bs {x y : V} (h : Gᶜ.Adj x y) := h.symm
  refine ⟨by grind,?_⟩
  intro wb
  obtain ⟨d,hd,bd⟩ := active
  have ne := bd.ne
  apply s.noR
  apply ds1347_six_copy G n m s.u x w b d s.v s.A s.B [x] [b,d]
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
  · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
  · simp only [List.length_cons,List.length_nil];omega
  · simp only [List.length_cons,List.length_nil];omega
  · apply Finset.disjoint_left.mpr;intro zL h h'; grind
  · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
private theorem ds1347_both_iso {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n m : ℕ}
    (s : ds1347_scene G n m) (x y : V) (hx : x∈s.A) (hy : y∈s.B)
    (xi : ∀ a∈s.A, x≠a → Gᶜ.Adj x a) (yi : ∀ b∈s.B, y≠b → Gᶜ.Adj y b) :
    False := by
  classical
  have ta := s.ta
  have tb := s.tb
  have tw := s.tw
  have tu := s.tu
  have tv := s.tv
  have ac := s.ac
  have bc := s.bc
  have wc := s.wc
  have hm := s.hm
  have hn := s.hn
  have au := s.au
  have bv := s.bv
  have rs {x y : V} (h : G.Adj x y) := h.symm
  have bs {x y : V} (h : Gᶜ.Adj x y) := h.symm
  have xany := ds1347_outside_red s x y hx hy xi yi
  have xw (w) (hw : w∈s.W) := xany w (Finset.mem_insert_of_mem hw)
  by_cases bactive : ∃ b∈s.B, ∃ d∈s.B, G.Adj b d
  · obtain ⟨b,hb,d,hd,bd⟩ := bactive
    have bdne := bd.ne
    have byne : b≠y := by intro e;subst b; exact (yi d hd bdne).2 bd
    have dyne : d≠y := by intro e;subst d; exact (yi b hb bdne.symm).2 bd.symm
    by_cases aactive : ∃ a∈s.A, ∃ c∈s.A, G.Adj a c
    · obtain ⟨a,ha,c,hc,ar⟩ := aactive
      have ax : a≠x := by intro e;subst a;exact (xi c hc ar.ne).2 ar
      have ab := ds1347_active_blue s a b ha hb ⟨c,hc,ar⟩ ⟨d,hd,bd⟩
      obtain ⟨w,hw,dw⟩ := ds1347_pick s.W [] (by simp only [List.length_nil,List.length_cons];omega)
      have wb := ds1347_outside_active s x w b hx hw hb (xw w hw) ⟨d,hd,bd⟩
      have wd := ds1347_outside_active s x w d hx hw hd (xw w hw) ⟨b,hb,bd.symm⟩
      apply s.noB
      apply ds1347_six_copy Gᶜ n m x a b w d y s.A s.B [x,a] [b,d,y]
      · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
      · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
      · simp only [List.length_cons,List.length_nil];omega
      · simp only [List.length_cons,List.length_nil];omega
      · apply Finset.disjoint_left.mpr;intro zL h h'; grind
      · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
      · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
    · have iso (a) (ha : a∈s.A) (c) (hc : c∈s.A) (ne : a≠c) : Gᶜ.Adj a c := ⟨ne,fun h => aactive ⟨a,ha,c,hc,h⟩⟩
      have aw (a) (ha : a∈s.A) (w) (hw : w∈s.W) := ds1347_outside_red s a y ha hy (iso a ha) yi w (Finset.mem_insert_of_mem hw)
      obtain ⟨a,ha,f,hf,af⟩ := ds1347_one_red s
      obtain ⟨c,hc,dc⟩ := ds1347_pick s.A [a] (by simp only [List.length_nil,List.length_cons];omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dc
      obtain ⟨w,hw,dw⟩ := ds1347_pick s.W [] (by simp only [List.length_nil,List.length_cons];omega)
      apply s.noR
      apply ds1347_six_copy G n m s.u c w a f s.v s.A s.B [a,c] [f]
      · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
      · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
      · simp only [List.length_cons,List.length_nil];omega
      · simp only [List.length_cons,List.length_nil];omega
      · apply Finset.disjoint_left.mpr;intro zL h h'; grind
      · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
      · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  · have iso (a) (ha : a∈s.B) (c) (hc : c∈s.B) (ne : a≠c) : Gᶜ.Adj a c := ⟨ne,fun h => bactive ⟨a,ha,c,hc,h⟩⟩
    obtain ⟨a,ha,c,hc,ac',q,hq,r,hr,qr,aq,cq,cr⟩ := ds1347_cross_blue s (s.A.erase x) s.B (Finset.erase_subset ..) (fun _ h=>h) (by rw [Finset.card_erase_of_mem hx];omega) (by omega)
    simp only [Finset.mem_erase] at ha hc
    have all (b) (hb : b∈s.B) (bq : b≠q) (w) (hw : w∈s.W) : G.Adj b w := by
      by_contra no
      have bw : Gᶜ.Adj b w := ⟨by grind,no⟩
      obtain ⟨d,hd,dd⟩ := ds1347_pick s.B [b,q] (by simp only [List.length_nil,List.length_cons];omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dd
      obtain ⟨e,he,de⟩ := ds1347_pick s.B [b,q,d] (by simp only [List.length_nil,List.length_cons];omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at de
      apply s.noB
      apply ds1347_six_copy Gᶜ n m x a q d e b s.A (insert w s.B) [x,a] [q,d,e,b]
      · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
      · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
      · simp only [List.length_cons,List.length_nil];omega
      · rw [Finset.card_insert_of_notMem (by grind : w∉s.B)];simp only [List.length_cons,List.length_nil];omega
      · apply Finset.disjoint_left.mpr;intro zL h h'; simp only [Finset.mem_insert] at h'; grind
      · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
      · intro leaf mem unused; simp only [Finset.mem_insert] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
    obtain ⟨b,hb,db⟩ := ds1347_pick s.B [q] (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at db
    obtain ⟨d,hd,dd⟩ := ds1347_pick s.B [q,b] (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dd
    obtain ⟨w,hw,dw⟩ := ds1347_pick s.W [] (by simp only [List.length_nil,List.length_cons];omega)
    obtain ⟨z,hz,dz⟩ := ds1347_pick s.W [w] (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dz
    apply s.noR
    apply ds1347_six_copy G n m s.u x w b z d s.A (insert s.v s.W) [x] [w,z]
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
    · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
    · simp only [List.length_cons,List.length_nil];omega
    · rw [Finset.card_insert_of_notMem (by grind : s.v∉s.W)];simp only [List.length_cons,List.length_nil];omega
    · apply Finset.disjoint_left.mpr;intro zL h h'; simp only [Finset.mem_insert] at h'; grind
    · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
    · intro leaf mem unused; simp only [Finset.mem_insert] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
private theorem ds1347_avoid_cross {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n m : ℕ}
    (s : ds1347_scene G n m) (I J : List V) (ai : 3+I.length ≤ s.A.card) (bj : 3+J.length ≤ s.B.card) :
    ∃ a c b d, a∈s.A ∧ c∈s.A ∧ b∈s.B ∧ d∈s.B ∧ a∉I ∧ c∉I ∧ b∉J ∧ d∉J ∧ a≠c ∧ b≠d ∧ Gᶜ.Adj a b ∧ Gᶜ.Adj c b ∧ Gᶜ.Adj c d := by
  classical
  have ta := s.ta
  have tb := s.tb
  have tw := s.tw
  have tu := s.tu
  have tv := s.tv
  have ac := s.ac
  have bc := s.bc
  have wc := s.wc
  have hm := s.hm
  have hn := s.hn
  have au := s.au
  have bv := s.bv
  have rs {x y : V} (h : G.Adj x y) := h.symm
  have bs {x y : V} (h : Gᶜ.Adj x y) := h.symm
  obtain ⟨a,ha,c,hc,ac',b,hb,d,hd,bd,ab,cb,cd⟩ := ds1347_cross_blue s (s.A\I.toFinset) (s.B\J.toFinset) Finset.sdiff_subset Finset.sdiff_subset (ds1347_room _ _ _ ai) (ds1347_room _ _ _ bj)
  simp only [Finset.mem_sdiff,List.mem_toFinset] at ha hc hb hd
  exact ⟨a,c,b,d,ha.1,hc.1,hb.1,hd.1,ha.2,hc.2,hb.2,hd.2,ac',bd,ab,cb,cd⟩
private theorem ds1347_leaf_and_iso {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n m : ℕ}
    (s : ds1347_scene G n m) (x z f : V) (hx : x∈s.A) (hz : z∈s.B) (hf : f∈s.B) (zf : G.Adj z f)
    (xi : ∀ a∈s.A, x≠a → Gᶜ.Adj x a) (zi : ∀ b∈s.B, z≠b → f≠b → Gᶜ.Adj z b)
    (active : ∀ b∈s.B, ∃ t∈s.B, G.Adj b t) :
    False := by
  classical
  have ta := s.ta
  have tb := s.tb
  have tw := s.tw
  have tu := s.tu
  have tv := s.tv
  have ac := s.ac
  have bc := s.bc
  have wc := s.wc
  have hm := s.hm
  have hn := s.hn
  have au := s.au
  have bv := s.bv
  have rs {x y : V} (h : G.Adj x y) := h.symm
  have bs {x y : V} (h : Gᶜ.Adj x y) := h.symm
  have zne := zf.ne
  have common (w) (hw : w∈s.W) (xw : G.Adj x w) (zw : G.Adj z w) : False := by
    apply s.noR
    apply ds1347_six_copy G n m s.u x w z f s.v s.A s.B [x] [z,f]
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
    · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
    · simp only [List.length_cons,List.length_nil];omega
    · simp only [List.length_cons,List.length_nil];omega
    · apply Finset.disjoint_left.mpr;intro zL h h'; grind
    · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
    · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  have separate (w t) (hw : w∈s.W) (ht : t∈s.W) (wt : w≠t) (xw : Gᶜ.Adj x w) (zt : Gᶜ.Adj z t) : False := by
    obtain ⟨a,c,b,d,ha,hc,hb,hd,da,dc,db,dd,ac',bd,ab,cb,cd⟩ := ds1347_avoid_cross s [x] [z,f] (by simp only [List.length_nil,List.length_cons];omega) (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at da dc db dd
    apply s.noB
    apply ds1347_six_copy Gᶜ n m x a b c d z (insert w s.A) (insert t s.B) [x,a,c] [z,f,b,d]
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
    · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
    · rw [Finset.card_insert_of_notMem (by grind : w∉s.A)];simp only [List.length_cons,List.length_nil];omega
    · rw [Finset.card_insert_of_notMem (by grind : t∉s.B)];simp only [List.length_cons,List.length_nil];omega
    · apply Finset.disjoint_left.mpr;intro zL h h'; simp only [Finset.mem_insert] at h; simp only [Finset.mem_insert] at h'; grind
    · intro leaf mem unused; simp only [Finset.mem_insert] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
    · intro leaf mem unused; simp only [Finset.mem_insert] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  by_cases redall : ∀ w∈s.W, G.Adj x w
  · have wb (w) (hw : w∈s.W) (b) (hb : b∈s.B) := ds1347_outside_active s x w b hx hw hb (redall w hw) (active b hb)
    obtain ⟨a,c,b,d,ha,hc,hb,hd,da,dc,db,dd,ac',bd,ab,cb,cd⟩ := ds1347_avoid_cross s [x] [z,f] (by simp only [List.length_nil,List.length_cons];omega) (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at da dc db dd
    obtain ⟨g,hg,dg⟩ := ds1347_pick s.B [z,f,b] (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dg
    obtain ⟨w,hw,dw⟩ := ds1347_pick s.W [] (by simp only [List.length_nil,List.length_cons];omega)
    obtain ⟨t,ht,dt⟩ := ds1347_pick s.W [w] (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dt
    apply s.noB
    apply ds1347_six_copy Gᶜ n m x a b w g z s.A (insert t s.B) [x,a] [z,f,b,g]
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
    · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
    · simp only [List.length_cons,List.length_nil];omega
    · rw [Finset.card_insert_of_notMem (by grind : t∉s.B)];simp only [List.length_cons,List.length_nil];omega
    · apply Finset.disjoint_left.mpr;intro zL h h'; simp only [Finset.mem_insert] at h'; grind
    · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
    · intro leaf mem unused; simp only [Finset.mem_insert] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  · push_neg at redall
    obtain ⟨w,hw,nx⟩ := redall
    have xb : Gᶜ.Adj x w := ⟨by grind,nx⟩
    have total (t) (ht : t∈s.W) : G.Adj z t := by
      by_contra nz
      have zt : Gᶜ.Adj z t := ⟨by grind,nz⟩
      have same : w=t := by by_contra ne;exact separate w t hw ht ne xb zt
      obtain ⟨k,hk,dk⟩ := ds1347_pick s.W [w] (by simp only [List.length_nil,List.length_cons];omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dk
      by_cases xr : G.Adj x k
      · by_cases zr : G.Adj z k
        · exact common k hk xr zr
        · exact separate w k hw hk (Ne.symm dk) xb ⟨by grind,zr⟩
      · exact separate k t hk ht (by grind) ⟨by grind,xr⟩ zt
    have aw (a) (ha : a∈s.A) (j) (hj : j∈s.W) : Gᶜ.Adj a j := by
      refine ⟨by grind,?_⟩
      intro aj
      apply s.noR
      apply ds1347_six_copy G n m s.u a j z f s.v s.A s.B [a] [z,f]
      · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
      · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
      · simp only [List.length_cons,List.length_nil];omega
      · simp only [List.length_cons,List.length_nil];omega
      · apply Finset.disjoint_left.mpr;intro zL h h'; grind
      · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
      · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
    obtain ⟨a,c,b,d,ha,hc,hb,hd,da,dc,db,dd,ac',bd,ab,cb,cd⟩ := ds1347_avoid_cross s [] [z,f] (by simp only [List.length_nil,List.length_cons];omega) (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at da dc db dd
    obtain ⟨a',ha',da'⟩ := ds1347_pick s.A [a] (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at da'
    obtain ⟨j,hj,dj⟩ := ds1347_pick s.W [] (by simp only [List.length_nil,List.length_cons];omega)
    obtain ⟨k,hk,dk⟩ := ds1347_pick s.W [j] (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dk
    apply s.noB
    apply ds1347_six_copy Gᶜ n m k a' j a b z s.A s.B [a,a'] [z,f,b]
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
    · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
    · simp only [List.length_cons,List.length_nil];omega
    · simp only [List.length_cons,List.length_nil];omega
    · apply Finset.disjoint_left.mpr;intro zL h h'; grind
    · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
    · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
private theorem ds1347_iso_active {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n m : ℕ}
    (s : ds1347_scene G n m) (x : V) (hx : x∈s.A) (xi : ∀ a∈s.A, x≠a → Gᶜ.Adj x a)
    (active : ∀ b∈s.B, ∃ t∈s.B, G.Adj b t) :
    False := by
  classical
  have ta := s.ta
  have tb := s.tb
  have tw := s.tw
  have tu := s.tu
  have tv := s.tv
  have ac := s.ac
  have bc := s.bc
  have wc := s.wc
  have hm := s.hm
  have hn := s.hn
  have au := s.au
  have bv := s.bv
  have rs {x y : V} (h : G.Adj x y) := h.symm
  have bs {x y : V} (h : Gᶜ.Adj x y) := h.symm
  obtain ⟨a,ha,b,hb,ab⟩ := ds1347_one_red s
  obtain ⟨f,hf,bf⟩ := active b hb
  have bn := bf.ne
  apply ds1347_leaf_and_iso s x f b hx hf hb bf.symm xi _ active
  intro d hd fd bd
  refine ⟨fd,?_⟩
  intro red
  apply s.noR
  apply ds1347_six_copy G n m s.u a b f d s.v s.A s.B [a] [b,f,d]
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
  · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
  · simp only [List.length_cons,List.length_nil];omega
  · simp only [List.length_cons,List.length_nil];omega
  · apply Finset.disjoint_left.mpr;intro zL h h'; grind
  · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
private theorem ds1347_blue_pool {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n m : ℕ}
    (s : ds1347_scene G n m) (b y : V) (hb : b∈s.B) (hy : y∈s.B) (byne : b≠y) (P : Finset V) (pa : P⊆s.A)
    (bp : ∀ x∈P, Gᶜ.Adj b x) (size : n+3 ≤ P.card+s.W.card)
    (yi : ∀ z∈s.B, y≠z → Gᶜ.Adj y z) (wb : ∀ w∈s.W, ∀ z∈s.B, Gᶜ.Adj w z) :
    False := by
  classical
  have ta := s.ta
  have tb := s.tb
  have tw := s.tw
  have tu := s.tu
  have tv := s.tv
  have ac := s.ac
  have bc := s.bc
  have wc := s.wc
  have hm := s.hm
  have hn := s.hn
  have au := s.au
  have bv := s.bv
  have rs {x y : V} (h : G.Adj x y) := h.symm
  have bs {x y : V} (h : Gᶜ.Adj x y) := h.symm
  obtain ⟨c,hc,dc⟩ := ds1347_pick s.B [b,y] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dc
  obtain ⟨d,hd,dd⟩ := ds1347_pick s.B [b,y,c] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dd
  obtain ⟨w,hw,dw⟩ := ds1347_pick s.W [] (by simp only [List.length_nil,List.length_cons];omega)
  obtain ⟨z,hz,dz⟩ := ds1347_pick s.W [w] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dz
  obtain ⟨t,ht,dt⟩ := ds1347_pick s.W [w,z] (by simp only [List.length_nil,List.length_cons];omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dt
  let L := P ∪ s.W.erase t
  have lp (a) : a∈L ↔ a∈P ∨ (a≠t ∧ a∈s.W) := by simp [L]
  have ptag (a) (ha : a∈P) := ta a (pa ha)
  have dis : Disjoint P (s.W.erase t) := by apply Finset.disjoint_left.mpr;intro x h1 h2;have hh := Finset.mem_erase.mp h2;grind
  have lc : n+2 ≤ L.card := by dsimp [L];rw [Finset.card_union_of_disjoint dis,Finset.card_erase_of_mem ht];omega
  apply s.noB
  apply ds1347_six_copy Gᶜ n m b w c z d y L (insert t s.B) [w,z] [b,c,d,y]
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
  · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
  · simp only [List.length_cons,List.length_nil];omega
  · rw [Finset.card_insert_of_notMem (by grind : t∉s.B)];simp only [List.length_cons,List.length_nil];omega
  · apply Finset.disjoint_left.mpr;intro zL h h'; simp only [Finset.mem_insert] at h'; grind
  · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  · intro leaf mem unused; simp only [Finset.mem_insert] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
private theorem ds1347_blue_complete_BW {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n m : ℕ}
    (s : ds1347_scene G n m) (y : V) (hy : y∈s.B) (yi : ∀ b∈s.B, y≠b → Gᶜ.Adj y b)
    (active : ∀ a∈s.A, ∃ x∈s.A, G.Adj a x) (wb : ∀ w∈s.W, ∀ z∈s.B, Gᶜ.Adj w z) :
    False := by
  classical
  have ta := s.ta
  have tb := s.tb
  have tw := s.tw
  have tu := s.tu
  have tv := s.tv
  have ac := s.ac
  have bc := s.bc
  have wc := s.wc
  have hm := s.hm
  have hn := s.hn
  have au := s.au
  have bv := s.bv
  have rs {x y : V} (h : G.Adj x y) := h.symm
  have bs {x y : V} (h : Gᶜ.Adj x y) := h.symm
  by_cases red : ∃ b∈s.B, ∃ d∈s.B, G.Adj b d
  · obtain ⟨b,hb,d,hd,bd⟩ := red
    have byne : b≠y := by intro e;subst b;exact (yi d hd bd.ne).2 bd
    apply ds1347_blue_pool s b y hb hy byne s.A (fun _ h => h) _ (by omega) yi wb
    intro a ha
    exact (ds1347_active_blue s a b ha hb (active a ha) ⟨d,hd,bd⟩).symm
  have complete (b) (hb : b∈s.B) (d) (hd : d∈s.B) (ne : b≠d) : Gᶜ.Adj b d := ⟨ne,fun e => red ⟨b,hb,d,hd,e⟩⟩
  let P := fun b => s.A.filter (fun a => ¬G.Adj b a)
  let R := fun b => s.A.filter (G.Adj b)
  have sum (b) : (R b).card+(P b).card=s.A.card := Finset.card_filter_add_card_filter_not ..
  have low (b) (hb : b∈s.B) : (P b).card+s.W.card<n+3 := by
    by_contra! size
    obtain ⟨d,hd,dd⟩ := ds1347_pick s.B [b] (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dd
    apply ds1347_blue_pool s b d hb hd (Ne.symm dd) (P b) (Finset.filter_subset ..) _ size (complete d hd) wb
    intro x hx
    obtain ⟨ha,neg⟩ := Finset.mem_filter.mp hx
    exact ⟨by grind,neg⟩
  have red3 (b) (hb : b∈s.B) : 3 ≤ (R b).card := by have := sum b;have := low b hb;omega
  have dis {b d} (hb : b∈s.B) (hd : d∈s.B) (bd : b≠d) : Disjoint (R b) (R d) := by
    apply Finset.disjoint_left.mpr
    intro a ha had
    obtain ⟨aa,ba⟩ := Finset.mem_filter.mp ha
    obtain ⟨_,da⟩ := Finset.mem_filter.mp had
    obtain ⟨c,hc,cn⟩ := ds1347_pick (R b) [a] (by have := red3 b hb;simp only [List.length_nil,List.length_cons];omega)
    obtain ⟨ca,bc'⟩ := Finset.mem_filter.mp hc
    have ne : c≠a := by simpa using cn
    exact ds1347_red_p4 s c a b d ca aa hb hd ne bd bc'.symm ba.symm da.symm
  let T := s.B.erase y
  have lower := Finset.card_nsmul_le_sum T (fun b => (R b).card) 3 (fun b h => red3 b (Finset.mem_erase.mp h).2)
  have un : (T.biUnion R).card=∑ b∈T, (R b).card := Finset.card_biUnion (by
    intro b hb d hd bd
    exact dis (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hd).2 bd)
  have sub : T.biUnion R ⊆ P y := by
    intro a ha
    obtain ⟨b,hb,ab⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨byne,bh⟩ := Finset.mem_erase.mp hb
    obtain ⟨aa,ba⟩ := Finset.mem_filter.mp ab
    exact Finset.mem_filter.mpr ⟨aa,fun ya => Finset.disjoint_left.mp (dis bh hy byne) ab (Finset.mem_filter.mpr ⟨aa,ya⟩)⟩
  have tc : T.card+1=s.B.card := Finset.card_erase_add_one hy
  have le := Finset.card_le_card sub
  have wl := s.wl
  have bound := low y hy
  simp only [nsmul_eq_mul,Nat.cast_id] at lower
  omega
private theorem ds1347_active_iso {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n m : ℕ}
    (s : ds1347_scene G n m) (y : V) (hy : y∈s.B) (yi : ∀ b∈s.B, y≠b → Gᶜ.Adj y b) (active : ∀ a∈s.A, ∃ x∈s.A, G.Adj a x) :
    False := by
  classical
  have ta := s.ta
  have tb := s.tb
  have tw := s.tw
  have tu := s.tu
  have tv := s.tv
  have ac := s.ac
  have bc := s.bc
  have wc := s.wc
  have hm := s.hm
  have hn := s.hn
  have au := s.au
  have bv := s.bv
  have rs {x y : V} (h : G.Adj x y) := h.symm
  have bs {x y : V} (h : Gᶜ.Adj x y) := h.symm
  have avoid (a w b : V) (ha : a∈s.A) (hw : w∈s.W) (hb : b∈s.B) (aw : G.Adj a w) (wb : G.Adj w b) : False := by
    obtain ⟨c,hc,ca⟩ := active a ha
    have ne := ca.ne
    apply s.noR
    apply ds1347_six_copy G n m s.u c a w b s.v s.A s.B [a,c] [b]
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
    · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
    · simp only [List.length_cons,List.length_nil];omega
    · simp only [List.length_cons,List.length_nil];omega
    · apply Finset.disjoint_left.mpr;intro zL h h'; grind
    · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
    · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  by_cases left : ∀ w∈s.W, ∀ a∈s.A, Gᶜ.Adj w a
  ·
    obtain ⟨a,c,b,d,ha,hc,hb,hd,da,dc,db,dd,ac',bd,ab,cb,cd⟩ := ds1347_avoid_cross s [] [y] (by simp only [List.length_nil,List.length_cons];omega) (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at da dc db dd
    obtain ⟨f,hf,df⟩ := ds1347_pick s.A [a] (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at df
    obtain ⟨w,hw,dw⟩ := ds1347_pick s.W [] (by simp only [List.length_nil,List.length_cons];omega)
    obtain ⟨t,ht,dt⟩ := ds1347_pick s.W [w] (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dt
    apply s.noB
    apply ds1347_six_copy Gᶜ n m w f t a b y s.A s.B [f,a] [b,y]
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
    · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
    · simp only [List.length_cons,List.length_nil];omega
    · simp only [List.length_cons,List.length_nil];omega
    · apply Finset.disjoint_left.mpr;intro zL h h'; grind
    · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
    · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
  · push_neg at left
    obtain ⟨w,hw,f,hf,nblue⟩ := left
    have fw : G.Adj f w := by by_contra neg;exact nblue ⟨by grind,fun e => neg e.symm⟩
    have wb (b) (hb : b∈s.B) : Gᶜ.Adj w b := ⟨by grind,fun e => avoid f w b hf hw hb fw e⟩
    apply ds1347_blue_complete_BW s y hy yi active
    intro t ht g hg
    refine ⟨by grind,?_⟩
    intro tg
    have twne : t≠w := by rintro rfl;exact (wb g hg).2 tg
    have ta' (a) (ha : a∈s.A) : Gᶜ.Adj t a := ⟨by grind,fun h => avoid a t g ha ht hg h.symm tg⟩
    obtain ⟨a,c,b,d,ha,hc,hb,hd,da,dc,db,dd,ac',bd,ab,cb,cd⟩ := ds1347_avoid_cross s [] [] (by simp only [List.length_nil,List.length_cons];omega) (by simp only [List.length_nil,List.length_cons];omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at da dc db dd
    apply s.noB
    apply ds1347_six_copy Gᶜ n m t a b c d w s.A s.B [a,c] [b,d]
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,and_true,not_or,or_false]; repeat' apply And.intro <;> grind
    · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]; grind
    · simp only [List.length_cons,List.length_nil];omega
    · simp only [List.length_cons,List.length_nil];omega
    · apply Finset.disjoint_left.mpr;intro zL h h'; grind
    · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
    · intro leaf mem unused; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; grind
private theorem ds1347_scene_impossible {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n m : ℕ}
    (s : ds1347_scene G n m)  :
    False := by
  classical
  have ta := s.ta
  have tb := s.tb
  have tw := s.tw
  have tu := s.tu
  have tv := s.tv
  have ac := s.ac
  have bc := s.bc
  have wc := s.wc
  have hm := s.hm
  have hn := s.hn
  have au := s.au
  have bv := s.bv
  have rs {x y : V} (h : G.Adj x y) := h.symm
  have bs {x y : V} (h : Gᶜ.Adj x y) := h.symm
  by_cases ai : ∃ x∈s.A, ∀ a∈s.A, x≠a → Gᶜ.Adj x a
  · obtain ⟨x,hx,xi⟩ := ai
    by_cases bi : ∃ y∈s.B, ∀ b∈s.B, y≠b → Gᶜ.Adj y b
    · obtain ⟨y,hy,yi⟩ := bi;exact ds1347_both_iso s x y hx hy xi yi
    · apply ds1347_iso_active s x hx xi
      intro b hb
      by_contra! no
      exact bi ⟨b,hb,fun y hy ne => ⟨ne,no y hy⟩⟩
  · have active (a) (ha : a∈s.A) : ∃ x∈s.A, G.Adj a x := by
      by_contra! no
      exact ai ⟨a,ha,fun x hx ne => ⟨ne,no x hx⟩⟩
    by_cases bi : ∃ y∈s.B, ∀ b∈s.B, y≠b → Gᶜ.Adj y b
    · obtain ⟨y,hy,yi⟩ := bi;exact ds1347_active_iso s y hy yi active
    · apply ds1347_complete_blue s
      intro a ha b hb
      apply ds1347_active_blue s a b ha hb (active a ha)
      by_contra! no
      exact bi ⟨b,hb,fun y hy ne => ⟨ne,no y hy⟩⟩

private def ds1347_six_pair {V : Type*} (G : SimpleGraph V) (s t : ℕ) : Prop :=
  ∃ (u v : V) (A B : Finset V), u≠v ∧ Disjoint A B ∧ u∉A ∧ u∉B ∧ v∉A ∧ v∉B ∧
    A.card=s ∧ B.card=t ∧ (∀ a∈A, G.Adj u a) ∧ ∀ b∈B, G.Adj v b

private theorem ds1347_six_extend {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    (n m : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) (h1 : n+2*m+8 ≤ Fintype.card V) (h2 : 2*n+5 ≤ Fintype.card V)
    (stars : ds1347_six_pair G (n+2) (m+3)) :
    (even_linked_double_star 3 n m).IsContained G ∨ (even_linked_double_star 3 n m).IsContained Gᶜ := by
  classical
  by_contra absent
  have red : ¬(even_linked_double_star 3 n m).IsContained G := fun h => absent (Or.inl h)
  have blue : ¬(even_linked_double_star 3 n m).IsContained Gᶜ := fun h => absent (Or.inr h)
  obtain ⟨u,v,A,B,uv,dis,uA,uB,vA,vB,ac,bc,au,bv⟩ := stars
  let W := (insert u (insert v (A∪B)))ᶜ
  have wmem (w : V) : w∈W ↔ w≠u ∧ w≠v ∧ w∉A ∧ w∉B := by simp [W]
  have wc := Finset.card_compl_add_card (insert u (insert v (A∪B)))
  rw [Finset.card_insert_of_notMem (by simp [uv,uA,uB]),Finset.card_insert_of_notMem (by simp [vA,vB]),
    Finset.card_union_of_disjoint dis] at wc
  change W.card+_=Fintype.card V at wc
  let tag (x : V) : ℕ := if x∈A then 0 else if x∈B then 1 else if x=u then 3 else if x=v then 4 else 2
  have ts (x : V) (ha : x∈B) : tag x=1 := by
    have na := Finset.disjoint_left.mp dis.symm ha
    simp [tag,ha,na]
  have tw (x : V) (ha : x∈W) : tag x=2 := by
    obtain ⟨xu,xv,xa,xb⟩ := (wmem x).mp ha
    simp [tag,xu,xv,xa,xb]
  apply ds1347_scene_impossible (G:=G) (n:=n) (m:=m)
  exact ⟨u,v,A,B,W,tag,fun x h => by simp [tag,h],ts,tw,by simp [tag,uA,uB],
    by simp [tag,vA,vB,Ne.symm uv],ac,bc,by omega,by omega,hm,hn,au,bv,red,blue⟩

private theorem ds1347_local_even_linked_double_star_six_spine_from_disjoint_stars
    (forest : ∀ (N s t : ℕ), 3 ≤ s → 3 ≤ t → max (2*max s t+1) (max s t+2*min s t) ≤ N →
      ∀ G : SimpleGraph (Fin N),
      let pair := fun (K : SimpleGraph (Fin N)) =>
        ∃ (u v : Fin N) (A B : Finset (Fin N)), u≠v ∧ Disjoint A B ∧ u∉A ∧ u∉B ∧ v∉A ∧ v∉B ∧
          A.card=s ∧ B.card=t ∧ (∀ a∈A, K.Adj u a) ∧ ∀ b∈B, K.Adj v b
      pair G ∨ pair Gᶜ)
    (n m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    simple_graph_ramsey_number (even_linked_double_star 3 n m) (even_linked_double_star 3 n m) =
      max (2*n+5) (n+2*m+8) := by
  classical
  apply le_antisymm
  · let N := max (2*n+5) (n+2*m+8)
    change simple_graph_ramsey_number _ _ ≤ N
    apply Nat.sInf_le
    refine ⟨by dsimp [N];omega,?_⟩
    intro G
    specialize forest N (n+2) (m+3) (by omega) (by omega) (by dsimp [N];omega) G
    have h1 : n+2*m+8 ≤ Fintype.card (Fin N) := by rw [Fintype.card_fin];exact le_max_right ..
    have h2 : 2*n+5 ≤ Fintype.card (Fin N) := by rw [Fintype.card_fin];exact le_max_left ..
    rcases forest with stars|stars
    · exact ds1347_six_extend G n m hm hmn h1 h2 stars
    · simpa using (ds1347_six_extend Gᶜ n m hm hmn h1 h2 stars).symm
  · have low := even_linked_double_star_ramsey_number_ge 3 n m hmn (by decide)
    omega

private theorem ds1347_local_even_linked_double_star_six_vertex_spine_ramsey_formula (n m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    simple_graph_ramsey_number (even_linked_double_star 3 n m) (even_linked_double_star 3 n m) =
      max (2*n+5) (n+2*m+8) := by
  apply ds1347_local_even_linked_double_star_six_spine_from_disjoint_stars _ n m hm hmn
  intro N s t hs ht h G
  exact ds1347_local_monochromatic_two_disjoint_stars_upper_of_three_leaves N s t hs ht (by omega) G

set_option maxHeartbeats 750000
open SimpleGraph Classical
open scoped BigOperators
private def ds1321_cover_cross {α β : Type*} (R : α → β → Prop) : β⊕α → β⊕α → Prop
  | .inl y,.inr x => R x y
  | .inr x,.inl y => R x y
  | _,_ => False

private theorem ds1321_cover_cross_symm {α β : Type*} (R : α → β → Prop) {a b} (h : ds1321_cover_cross R a b) :
    ds1321_cover_cross R b a := by cases a <;> cases b <;> exact h

private def ds1321_cover_ordered {α β : Type*} (R : α → β → Prop) (d : β) (P : List (β⊕α)) : Prop :=
  P.head?=some (.inl d) ∧ (∃ x, P.getLast?=some (.inr x)) ∧ P.Nodup ∧ P.IsChain (ds1321_cover_cross R)

private def ds1321_cover_flat {α β : Type*} (L : List (β×α)) : List (β⊕α) :=
  L.flatMap (fun e => [Sum.inl e.1,Sum.inr e.2])

private theorem ds1321_cover_flatten {α β : Type*} {R : α → β → Prop} (y : β) (P : List (β⊕α))
    (last : ∃ x, (Sum.inl y::P).getLast?=some (.inr x))
    (chain : (Sum.inl y::P).IsChain (ds1321_cover_cross R)) :
    ∃ L : List (β×α), ds1321_cover_flat L=Sum.inl y::P := by
  cases P with
  | nil => obtain ⟨x,h⟩ := last; simp at h
  | cons a P =>
    cases a with
    | inl v => exact False.elim (List.isChain_cons_cons.mp chain).1
    | inr x =>
      cases P with
      | nil => exact ⟨[(y,x)],rfl⟩
      | cons b tail =>
        cases b with
        | inr a => exact False.elim (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp chain).2).1
        | inl w =>
          obtain ⟨L,h⟩ := ds1321_cover_flatten w tail (by simpa using last) (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp chain).2).2
          refine ⟨(y,x)::L,?_⟩
          change Sum.inl y::Sum.inr x::ds1321_cover_flat L=_
          rw [h]
termination_by P.length

private theorem ds1321_cover_inl_flat {α β : Type*} (L : List (β×α)) (y : β) :
    Sum.inl y ∈ ds1321_cover_flat L ↔ y ∈ L.map Prod.fst := by
  induction L with
  | nil => simp [ds1321_cover_flat]
  | cons e L ih =>
    change (Sum.inl y∈Sum.inl e.1::Sum.inr e.2::ds1321_cover_flat L) ↔ _
    simp [ih]

private theorem ds1321_cover_inr_flat {α β : Type*} (L : List (β×α)) (x : α) :
    Sum.inr x ∈ ds1321_cover_flat L ↔ x ∈ L.map Prod.snd := by
  induction L with
  | nil => simp [ds1321_cover_flat]
  | cons e L ih =>
    change (Sum.inr x∈Sum.inl e.1::Sum.inr e.2::ds1321_cover_flat L) ↔ _
    simp [ih]

private theorem ds1321_cover_flat_nodup {α β : Type*} {L : List (β×α)} (nd : (ds1321_cover_flat L).Nodup) :
    (L.map Prod.fst).Nodup ∧ (L.map Prod.snd).Nodup := by
  induction L with
  | nil => simp
  | cons e L ih =>
    change (Sum.inl e.1::Sum.inr e.2::ds1321_cover_flat L).Nodup at nd
    obtain ⟨cy,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨cx,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨ay,ax⟩ := ih nd
    simp only [List.map_cons,List.nodup_cons]
    exact ⟨⟨fun h => cy (List.mem_cons_of_mem _ ((ds1321_cover_inl_flat L _).mpr h)),ay⟩,
      fun h => cx ((ds1321_cover_inr_flat L _).mpr h),ax⟩

private theorem ds1321_cover_longest {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) (d : β)
    (x : α) (h : R x d) : ∃ P, ds1321_cover_ordered R d P ∧ ∀ Q, ds1321_cover_ordered R d Q → Q.length ≤ P.length := by
  classical
  let lengths := (Finset.range (Fintype.card (β⊕α)+1)).filter (fun l => ∃ P, ds1321_cover_ordered R d P ∧ P.length=l)
  have member (P) (hp : ds1321_cover_ordered R d P) : P.length ∈ lengths := by
    have sz := (List.toFinset_card_of_nodup hp.2.2.1).symm.trans_le P.toFinset.card_le_univ
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),P,hp,rfl⟩
  let base : List (β⊕α) := [.inl d,.inr x]
  have ok : ds1321_cover_ordered R d base := ⟨rfl,⟨x,rfl⟩,by simp [base],by simpa [base,ds1321_cover_cross] using h⟩
  obtain ⟨l,hl,maxi⟩ := lengths.exists_max_image id ⟨_,member base ok⟩
  obtain ⟨P,hp,eq⟩ := (Finset.mem_filter.mp hl).2
  exact ⟨P,hp,fun Q hq => eq ▸ maxi Q.length (member Q hq)⟩

private theorem ds1321_cover_contradict_growth {α β : Type*} [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} {d : β} {P Q : List (β⊕α)} (hp : ds1321_cover_ordered R d P)
    (maxi : ∀ T, ds1321_cover_ordered R d T → T.length ≤ P.length)
    (z : α) (c : β) (zr : Sum.inr z∉P) (cc : Sum.inl c∉P)
    (head : Q.head?=P.head?) (last : Q.getLast?=P.getLast?) (ch : Q.IsChain (ds1321_cover_cross R))
    (len : Q.length=P.length+2) (seteq : Q.toFinset=insert (Sum.inr z) (insert (Sum.inl c) P.toFinset)) : False := by
  have nd : Q.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(Q : Multiset (β⊕α)))).mp
    change Q.toFinset.card = Q.length
    rw [seteq,Finset.card_insert_of_notMem (by simp [zr]),Finset.card_insert_of_notMem (by simpa using cc),
      List.toFinset_card_of_nodup hp.2.2.1,len]
  have too := maxi Q ⟨head.trans hp.1, last ▸ hp.2.1, nd, ch⟩
  omega

private theorem ds1321_cover_insert_row {α β : Type*} [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} {d y h : β} {x z : α} (A D : List (β⊕α))
    (hp : ds1321_cover_ordered R d (A++(.inl y)::(.inr x)::D))
    (maxi : ∀ T, ds1321_cover_ordered R d T → T.length ≤ (A++(.inl y)::(.inr x)::D).length)
    (zr : Sum.inr z∉A++(.inl y)::(.inr x)::D) (hh : Sum.inl h∉A++(.inl y)::(.inr x)::D)
    (zy : R z y) (zh : R z h) (xh : R x h) : False := by
  let Q := A++(Sum.inl y)::(Sum.inr z)::(Sum.inl h)::(Sum.inr x)::D
  apply ds1321_cover_contradict_growth (Q:=Q) hp maxi z h zr hh
  · cases A <;> rfl
  · simp [Q,List.getLast?_append_of_ne_nil, List.cons_ne_nil]
  · have ⟨start,_,rest⟩ := List.isChain_append_cons_cons.mp hp.2.2.2
    exact List.isChain_append_cons_cons.mpr ⟨start,zy,List.isChain_cons_cons.mpr ⟨zh,List.isChain_cons_cons.mpr ⟨xh,rest⟩⟩⟩
  · simp [Q]; omega
  · ext a; simp [Q]; tauto

private theorem ds1321_cover_cross_rows {α β : Type*} [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} {d y v h : β} {x b z : α} (A M D : List (β⊕α))
    (hp : ds1321_cover_ordered R d (A++(.inl y)::(.inr x)::(M++(.inl v)::(.inr b)::D)))
    (maxi : ∀ T, ds1321_cover_ordered R d T → T.length ≤ (A++(.inl y)::(.inr x)::(M++(.inl v)::(.inr b)::D)).length)
    (zr : Sum.inr z∉A++(.inl y)::(.inr x)::(M++(.inl v)::(.inr b)::D))
    (hh : Sum.inl h∉A++(.inl y)::(.inr x)::(M++(.inl v)::(.inr b)::D))
    (zy : R z y) (zv : R z v) (xh : R x h) (bh : R b h) : False := by
  let left := A++[Sum.inl y]
  let middle := (Sum.inr x)::M
  let right := (Sum.inr b)::D
  let Q := (A++[Sum.inl y,Sum.inr z,Sum.inl v])++(middle.reverse++Sum.inl h::right)
  apply ds1321_cover_contradict_growth (Q:=Q) hp maxi z h zr hh
  · cases A <;> rfl
  · have rhs : A++Sum.inl y::Sum.inr x::(M++Sum.inl v::Sum.inr b::D) =
        (A++[Sum.inl y,Sum.inr x]++M++[Sum.inl v])++right := by simp [right,List.append_assoc]
    have lhs : Q=(A++[Sum.inl y,Sum.inr z,Sum.inl v]++middle.reverse++[Sum.inl h])++right := by
      simp [Q,List.append_assoc]
    rw [rhs,lhs,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _ : right≠[]),
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _ : right≠[])]
  · have big : (left++(middle++Sum.inl v::right)).IsChain (ds1321_cover_cross R) := by
      simpa [left,middle,right,List.append_assoc] using hp.2.2.2
    have old := big.right_of_append
    have mc := old.left_of_append
    have rc := old.right_of_append
    have rev := List.isChain_reverse.mpr (mc.imp (fun _ _ e => ds1321_cover_cross_symm R e))
    have tail : (Sum.inl h::right).IsChain (ds1321_cover_cross R) := List.isChain_cons_cons.mpr ⟨bh,rc.tail⟩
    have center : (middle.reverse++Sum.inl h::right).IsChain (ds1321_cover_cross R) := rev.append tail (by
      intro a ha b hb
      have ax : a=Sum.inr x := Eq.symm (by simpa [middle] using ha)
      have bc : b=Sum.inl h := Eq.symm (by simpa using hb)
      simpa [ax,bc,ds1321_cover_cross] using xh)
    have lch : (A++[Sum.inl y,Sum.inr z,Sum.inl v]).IsChain (ds1321_cover_cross R) :=
      List.isChain_append_cons_cons.mpr ⟨big.left_of_append,zy,by simpa [ds1321_cover_cross] using zv⟩
    apply lch.append center
    intro a ha b hb
    have av : a=Sum.inl v := Eq.symm (by simpa using ha)
    have bLast : b∈middle.getLast? := by
      rw [List.head?_append_of_ne_nil middle.reverse (by simp [middle] : middle.reverse≠[]),List.head?_reverse] at hb
      exact hb
    have e := (List.isChain_append.mp old).2.2 b bLast (Sum.inl v) (by simp)
    exact av ▸ ds1321_cover_cross_symm R e
  · simp [Q,left,middle,right]; omega
  · ext a; simp [Q,left,middle,right]; tauto

private theorem ds1321_cover_flat_app {α β : Type*} (A D : List (β×α)) :
    ds1321_cover_flat (A++D)=ds1321_cover_flat A++ds1321_cover_flat D := List.flatMap_append ..

private theorem ds1321_cover_two_positions {γ : Type*} [DecidableEq γ] {a b : γ} (L : List γ) (ha : a∈L)
    (hb : b∈L) (ne : a≠b) :
    ∃ U M D, L=U++a::(M++b::D) ∨ L=U++b::(M++a::D) := by
  induction L with
  | nil => simp at ha
  | cons c L ih =>
    by_cases ca : c=a
    · subst c
      obtain ⟨M,D,eq⟩ := List.mem_iff_append.mp ((List.mem_cons.mp hb).resolve_left (Ne.symm ne))
      exact ⟨[],M,D,Or.inl (by simp [eq])⟩
    by_cases cb : c=b
    · subst c
      obtain ⟨M,D,eq⟩ := List.mem_iff_append.mp ((List.mem_cons.mp ha).resolve_left ne)
      exact ⟨[],M,D,Or.inr (by simp [eq])⟩
    obtain ⟨U,M,D,e|e⟩ := ih ((List.mem_cons.mp ha).resolve_left (Ne.symm ca)) ((List.mem_cons.mp hb).resolve_left (Ne.symm cb))
    · exact ⟨c::U,M,D,Or.inl (by simp [e])⟩
    · exact ⟨c::U,M,D,Or.inr (by simp [e])⟩

private theorem ds1321_cover_full_row_order {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R] (d : β) (univD : ∀ x, R x d) (a : α) (δ : ℕ)
    (ns : Fintype.card α ≤ δ) (nc : Fintype.card β + 2 ≤ 2*δ)
    (deg : ∀ x, δ ≤ (Finset.univ.filter (R x)).card) :
    ∃ L : List (β×α), ds1321_cover_ordered R d (ds1321_cover_flat L) ∧ L.length=Fintype.card α := by
  classical
  obtain ⟨P,hp,maxi⟩ := ds1321_cover_longest R d a (univD a)
  have rep : ∃ L : List (β×α), ds1321_cover_flat L=P := by
    cases P with
    | nil => have h := hp.1; simp at h
    | cons v P =>
      have eq : v=Sum.inl d := by simpa using hp.1
      subst v
      exact ds1321_cover_flatten d P hp.2.1 hp.2.2.2
  obtain ⟨L,rfl⟩ := rep
  refine ⟨L,hp,?_⟩
  have ⟨hnc,hnr⟩ := ds1321_cover_flat_nodup hp.2.2.1
  let C := (L.map Prod.fst).toFinset
  let S := (L.map Prod.snd).toFinset
  have cs : C.card=L.length := by simpa [C] using List.toFinset_card_of_nodup hnc
  have ss : S.card=L.length := by simpa [S] using List.toFinset_card_of_nodup hnr
  have le := S.card_le_univ
  rw [ss] at le
  by_contra diff
  have short : L.length < Fintype.card α := lt_of_le_of_ne le diff
  obtain ⟨z,hz⟩ : ∃ z : α, z∉S := by
    by_contra! all
    have eq : S=Finset.univ := Finset.eq_univ_iff_forall.mpr all
    simp [eq] at ss; omega
  let N (x : α) : Finset β := Finset.univ.filter (R x)
  let T := L.toFinset.filter (fun e => R z e.1)
  let O (e : β×α) := N e.2 \ C
  have zfresh : Sum.inr z∉ds1321_cover_flat L := fun h => hz (List.mem_toFinset.mpr ((ds1321_cover_inr_flat L z).mp h))
  have fresh {y : β} (h : y∉C) : Sum.inl y∉ds1321_cover_flat L :=
    fun hy => h (List.mem_toFinset.mpr ((ds1321_cover_inl_flat L y).mp hy))
  have inside {e : β×α} (he : e∈T) : e∈L := List.mem_toFinset.mp (Finset.mem_filter.mp he).1
  have single {e : β×α} (he : e∈T) {y : β} (outside : y∉C) (nz : R z y) (nr : R e.2 y) : False := by
    obtain ⟨A,D,rep⟩ := List.mem_iff_append.mp (inside he)
    have eq : ds1321_cover_flat L= ds1321_cover_flat A++(.inl e.1)::(.inr e.2)::ds1321_cover_flat D := by
      rw [rep,ds1321_cover_flat_app]; rfl
    exact ds1321_cover_insert_row (ds1321_cover_flat A) (ds1321_cover_flat D) (eq ▸ hp) (eq ▸ maxi) (eq ▸ zfresh) (eq ▸ fresh outside)
      (Finset.mem_filter.mp he).2 nz nr
  have distinct : (T : Set (β×α)).PairwiseDisjoint O := by
    intro e he f hf nef
    apply Finset.disjoint_left.mpr
    intro y ey fy
    obtain ⟨en,out⟩ := Finset.mem_sdiff.mp ey
    obtain ⟨fn,_⟩ := Finset.mem_sdiff.mp fy
    have surgery {e f : β×α} (he : e∈T) (hf : f∈T) (en : y∈N e.2) (fn : y∈N f.2)
        (A M D : List (β×α)) (rep : L=A++e::(M++f::D)) : False := by
      have eq : ds1321_cover_flat L=ds1321_cover_flat A++(.inl e.1)::(.inr e.2)::(ds1321_cover_flat M++(.inl f.1)::(.inr f.2)::ds1321_cover_flat D) := by
        simp [rep,ds1321_cover_flat]
      exact ds1321_cover_cross_rows (ds1321_cover_flat A) (ds1321_cover_flat M) (ds1321_cover_flat D)
        (eq ▸ hp) (eq ▸ maxi) (eq ▸ zfresh) (eq ▸ fresh out) (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2
        (Finset.mem_filter.mp en).2 (Finset.mem_filter.mp fn).2
    obtain ⟨A,M,D,eq|eq⟩ := ds1321_cover_two_positions L (inside he) (inside hf) nef
    · exact surgery he hf en fn A M D eq
    · exact surgery hf he fn en A M D eq
  have cover : T.biUnion O ⊆ (C∪N z)ᶜ := by
    intro y hy
    obtain ⟨e,he,ey⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨en,out⟩ := Finset.mem_sdiff.mp ey
    apply Finset.mem_compl.mpr
    intro bad
    exact (Finset.mem_union.mp bad).elim out (fun nz => single he out (Finset.mem_filter.mp nz).2 (Finset.mem_filter.mp en).2)
  have hsum := Finset.card_le_card cover
  rw [Finset.card_biUnion distinct] at hsum
  have fi : T.image Prod.fst = C∩N z := by
    ext y
    simp [T,C,N]
  have inj : Set.InjOn Prod.fst (T : Set (β×α)) := by
    intro e he f hf eq
    exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnc)).mp hnc e (inside he) f (inside hf) eq
  have common : (C∩N z).card=T.card := by rw [←fi,Finset.card_image_of_injOn inj]
  have dmem : d∈C := List.mem_toFinset.mpr ((ds1321_cover_inl_flat L d).mp (List.mem_of_mem_head? (by simp [hp.1])))
  have tp : 1 ≤ T.card := by
    rw [←common]
    exact Finset.card_pos.mpr ⟨d,Finset.mem_inter.mpr ⟨dmem,Finset.mem_filter.mpr ⟨Finset.mem_univ _,univD z⟩⟩⟩
  let q := δ-L.length-1
  have delta : δ=L.length+1+q := by dsimp [q]; omega
  have each (e : β×α) (_ : e∈T) : 1+q ≤ (O e).card := by
    have s := Finset.card_le_card_sdiff_add_card (s:=N e.2) (t:=C)
    have h := deg e.2
    change δ ≤ (N e.2).card at h
    change _ ≤ ((N e.2)\C).card
    omega
  have lower : T.card + T.card*q ≤ ∑ e ∈ T, (O e).card := by
    calc
      _ = ∑ _ ∈ T, (1+q) := by simp [Nat.mul_add]
      _ ≤ _ := Finset.sum_le_sum each
  have mult : q ≤ T.card*q := by simpa using Nat.mul_le_mul_right q tp
  have all := Finset.card_compl_add_card (C∪N z)
  have split := Finset.card_inter_add_card_union C (N z)
  have nz := deg z
  change δ ≤ (N z).card at nz
  omega

private theorem ds1321_cover_read_order {α β : Type*} {R : α → β → Prop} (L : List (β×α)) (ch : (ds1321_cover_flat L).IsChain (ds1321_cover_cross R)) :
    (∀ e∈L, R e.2 e.1) ∧ L.IsChain (fun e f => R e.2 f.1) := by
  induction L with
  | nil => simp
  | cons e L ih =>
    change (Sum.inl e.1::Sum.inr e.2::ds1321_cover_flat L).IsChain _ at ch
    obtain ⟨self,rest⟩ := List.isChain_cons_cons.mp ch
    obtain ⟨others,steps⟩ := ih rest.tail
    refine ⟨?_,?_⟩
    · intro f hf; rcases List.mem_cons.mp hf with rfl|h; exact self; exact others _ h
    · cases L with
      | nil => simp
      | cons f L =>
        exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp rest).1,steps⟩

private theorem ds1347_local_row_cover {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k δ : ℕ)
    (S H : Finset V) (dis : Disjoint S H) (hs : S.card=k+1) (d : k+1 ≤ δ) (h : H.card+1 ≤ 2*δ)
    (deg : ∀ s∈S, δ ≤ (H.filter (G.Adj s)).card) :
    ∃ X : Fin (k+1) ↪ V, ∃ Y : Fin k ↪ V, (∀ i, X i∈S) ∧ (∀ i, Y i∈H) ∧
      ∀ i, G.Adj (X i.castSucc) (Y i) ∧ G.Adj (X i.succ) (Y i) := by
  classical
  let R (x : ↥S) (y : Option ↥H) := y.elim True (fun v => G.Adj x.val v.val)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have minrow (x : ↥S) : δ+1 ≤ (Finset.univ.filter (R x)).card := by
    let A := (Finset.univ : Finset ↥H).filter (fun y => G.Adj x.val y.val)
    have cardA : A.card=(H.filter (G.Adj x.val)).card := by
      change (H.attach.filter (fun y : ↥H => G.Adj x.val y.val)).card=_
      rw [Finset.filter_attach]; simp
    let f : ↥H ↪ Option ↥H := ⟨some,Option.some_injective _⟩
    have iso : (Finset.univ.filter (R x))=insert none (A.map f) := by
      ext y; cases y <;> simp [R,A,f]
    rw [iso,Finset.card_insert_of_notMem (by simp [f]),Finset.card_map,cardA]
    have := deg x x.property; omega
  obtain ⟨L,ok,sz⟩ := ds1321_cover_full_row_order R none (fun _=> trivial) ⟨a,ha⟩ (δ+1)
    (by simpa [hs] using (show k+1 ≤ δ+1 by omega)) (by simp; omega) minrow
  have size : L.length=k+1 := by simpa [hs] using sz
  let e (i : Fin (k+1)) := L.get ⟨i.val,by rw [size]; exact i.isLt⟩
  have ⟨nc,nr⟩ := ds1321_cover_flat_nodup ok.2.2.1
  have rinj : Function.Injective (fun i => (e i).2) := by
    intro i j eq
    let a : Fin (L.map Prod.snd).length := ⟨i.val,by rw [List.length_map,size];exact i.isLt⟩
    let b : Fin (L.map Prod.snd).length := ⟨j.val,by rw [List.length_map,size];exact j.isLt⟩
    have ab : (L.map Prod.snd).get a=(L.map Prod.snd).get b := by simpa [a,b,e,List.get_eq_getElem] using eq
    have same := congrArg (fun z : Fin (L.map Prod.snd).length => z.val) ((List.nodup_iff_injective_get.mp nr) ab)
    exact Fin.ext same
  have cinj : Function.Injective (fun i => (e i).1) := by
    intro i j eq
    let a : Fin (L.map Prod.fst).length := ⟨i.val,by rw [List.length_map,size];exact i.isLt⟩
    let b : Fin (L.map Prod.fst).length := ⟨j.val,by rw [List.length_map,size];exact j.isLt⟩
    have ab : (L.map Prod.fst).get a=(L.map Prod.fst).get b := by simpa [a,b,e,List.get_eq_getElem] using eq
    have same := congrArg (fun z : Fin (L.map Prod.fst).length => z.val) ((List.nodup_iff_injective_get.mp nc) ab)
    exact Fin.ext same
  have start : (e 0).1=none := by
    have head := ok.1
    cases L with
    | nil => simp at size
    | cons f D => simpa [e,ds1321_cover_flat] using head
  have col (i : Fin k) : ((e i.succ).1).isSome := by
    apply Option.isSome_iff_ne_none.mpr
    intro bad; have eq := cinj (bad.trans start.symm)
    have v := congrArg Fin.val eq; simp at v
  let y (i : Fin k) := (e i.succ).1.get (col i)
  have sy (i : Fin k) : some (y i)=(e i.succ).1 := Option.some_get _
  let X : Fin (k+1) ↪ V := ⟨fun i => (e i).2.val,fun _ _ eq => rinj (Subtype.ext eq)⟩
  let Y : Fin k ↪ V := ⟨fun i => (y i).val,by
    intro i j eq
    have same := congrArg some (Subtype.ext eq : y i=y j)
    rw [sy,sy] at same
    exact Fin.succ_inj.mp (cinj same)⟩
  have ⟨self,steps⟩ := ds1321_cover_read_order L ok.2.2.2
  refine ⟨X,Y,fun i => (e i).2.property,fun i => (y i).property,?_⟩
  intro i
  have next : R (e i.castSucc).2 (e i.succ).1 := (List.isChain_iff_getElem.mp steps) i.val (by rw [size]; omega)
  have here := self (e i.succ) (List.get_mem ..)
  rw [←sy i] at next here
  exact ⟨next,here⟩

open SimpleGraph Classical
open scoped BigOperators

private theorem ds1321_order_implies_ramsey (k : ℕ) (hk : 3 ≤ k)
    (order : ∀ G : SimpleGraph (Fin (3*k-1)), ∃ Z : Fin (2*k) ↪ Fin (3*k-1),
      (∀ i, G.Adj (Z i) (Z (finRotate _ i))) ∨ (∀ i, Gᶜ.Adj (Z i) (Z (finRotate _ i)))) :
    simple_graph_ramsey_number (cycleGraph (2*k)) (cycleGraph (2*k)) ≤ 3*k-1 := by
  have adj {q : ℕ} (hq : 2 ≤ q) (i j : Fin q) (h : (cycleGraph q).Adj i j) :
      finRotate q i=j ∨ finRotate q j=i := by
    cases q with
    | zero => omega
    | succ q =>
      cases q with
      | zero => omega
      | succ q =>
        simp only [finRotate_apply]
        rcases cycleGraph_adj.mp h with e|e
        · right; simpa only [add_comm] using (sub_eq_iff_eq_add.mp e).symm
        · left; simpa only [add_comm] using (sub_eq_iff_eq_add.mp e).symm
  have copy (K : SimpleGraph (Fin (3*k-1))) (Z : Fin (2*k) ↪ Fin (3*k-1))
      (cycle : ∀ i, K.Adj (Z i) (Z (finRotate _ i))) : (cycleGraph (2*k)).IsContained K := by
    refine ⟨⟨⟨Z,?_⟩,Z.injective⟩⟩
    intro i j e
    rcases adj (by omega) i j e with h|h
    · exact h ▸ cycle i
    · exact h ▸ (cycle j).symm
  apply Nat.sInf_le
  refine ⟨by omega,?_⟩
  intro G
  obtain ⟨Z,red|blue⟩ := order G
  · exact Or.inl (copy G Z red)
  · exact Or.inr (copy Gᶜ Z blue)

private theorem ds1347_local_even_linked_double_star_ramsey_from_two_spine_lengths
    (four : ∀ n m : ℕ, 2 ≤ m → m ≤ n →
      simple_graph_ramsey_number (even_linked_double_star 2 n m) (even_linked_double_star 2 n m) =
        max (2*n+3) (n+2*m+5))
    (six : ∀ n m : ℕ, 2 ≤ m → m ≤ n →
      simple_graph_ramsey_number (even_linked_double_star 3 n m) (even_linked_double_star 3 n m) =
        max (2*n+5) (n+2*m+8))
    (p n m : ℕ) (hp : 2 ≤ p) (hm : 2 ≤ m) (hmn : m ≤ n) :
    simple_graph_ramsey_number (even_linked_double_star p n m) (even_linked_double_star p n m) =
      max (2*n+2*p-1) (n+2*m+3*p-1) := by
  classical
  apply even_linked_double_star_four_input_reduction _ _ _ _ p n m hp hm hmn
  · intro k hk
    apply ds1321_order_implies_ramsey k hk
    intro G
    obtain ⟨Z,_,col⟩ := even_cycle_diagonal_ramsey_upper_on_subset G k hk Finset.univ (by simp)
    exact ⟨Z,col⟩
  · intro q a b hq hb hba small
    have eq : q=2 ∨ q=3 := by omega
    rcases eq with rfl|rfl
    · convert four a b hb hba using 1 <;> congr 1 <;> omega
    · convert six a b hb hba using 1 <;> congr 1 <;> omega
  · intro N k G _ S H δ dis hs d h deg
    exact ds1347_local_row_cover G k δ S H dis hs d h deg
  · intro N t ht W G _ D cyc
    exact marked_cycle_degree_sum_bound G D t ht cyc

theorem even_linked_double_star_ramsey_conjecture
    (p n m : ℕ) (hp : 2 ≤ p) (hm : 2 ≤ m) (hnm : m ≤ n) :
    simple_graph_ramsey_number (even_linked_double_star p n m)
      (even_linked_double_star p n m) =
      max (2 * n + 2 * p - 1) (n + 2 * m + 3 * p - 1) := by
  exact ds1347_local_even_linked_double_star_ramsey_from_two_spine_lengths
    ds1347_local_even_linked_double_star_four_vertex_spine_ramsey_formula
    ds1347_local_even_linked_double_star_six_vertex_spine_ramsey_formula p n m hp hm hnm
