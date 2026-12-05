import AFTD.Prelude
import AFTD.Kb.Tcs.CliqueWithPartialGateway
import AFTD.Kb.Tcs.PartialGatewayLaplacianRows
import AFTD.Kb.Tcs.SimpleWalkPartialGatewayTwoClassHits
import AFTD.Kb.Tcs.SimpleWalkDensePendantIndexFormula
import AFTD.Kb.Tcs.PartialGatewayIndexBranch
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.FiniteSymmetricSumSumType
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# simple_walk_partial_gateway_branch_description

Topic: graphs   Node: 7a1219d48c94

Provenance: helper lemma. Fixed-size path-complete structures, https://arxiv.org/html/2411.13439v1, section 4, studied here for the different hitting-time index in arXiv:2611.34295, section 3.

On the partial gateway with a path of length 1≤t≤2p and p≥16, the index is the maximum of four explicit rational branches of the number of gateway neighbors.
-/

open Finset

private theorem gatewayPairsClique_with_partial_gateway_connected {p : ℕ} (S : Finset (Fin p)) (hs : S.Nonempty) :
    (clique_with_partial_gateway S).Connected := by
  let G := clique_with_partial_gateway S
  obtain ⟨r,hr⟩ := hs
  let g : Unit ⊕ Fin p := .inl ()
  have reach (x : Unit ⊕ Fin p) : G.Reachable g x := by
    rcases x with u|x
    · cases u; exact SimpleGraph.Reachable.refl _
    · have hgr : G.Adj g (.inr r) := hr
      by_cases he : r=x
      · subst x; exact hgr.reachable
      · have hx : G.Adj (.inr r) (.inr x) := he
        exact hgr.reachable.trans hx.reachable
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

private theorem gatewayPairsPartial_gateway_sum_two_classes {p : ℕ} (S : Finset (Fin p)) (a b : ℚ) :
    (∑ x : Fin p, if x∈S then a else b)=(S.card:ℚ)*a+((p:ℚ)-S.card)*b := by
  classical
  rw [← S.sum_add_sum_compl (fun x => if x∈S then a else b)]
  have hh : (∑ x∈S, if x∈S then a else b)=∑ _x∈S,a := sum_congr rfl fun x hx => if_pos hx
  have hh' : (∑ x∈Sᶜ, if x∈S then a else b)=∑ _x∈Sᶜ,b :=
    sum_congr rfl fun x hx => if_neg (mem_compl.mp hx)
  rw [hh,hh']
  have hs : S.card ≤ p := by simpa only [Fintype.card_fin] using S.card_le_univ
  simp only [sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,Nat.cast_sub hs]

private theorem gatewayPairsPartial_gateway_card_edges (p : ℕ) (S : Finset (Fin p)) [DecidableRel (clique_with_partial_gateway S).Adj] :
    ((clique_with_partial_gateway S).edgeFinset.card:ℚ)=(p:ℚ)*(p-1)/2+S.card := by
  let G := clique_with_partial_gateway S
  obtain ⟨hg,_,hi⟩ := partial_gateway_laplacian_rows p S (fun _ => 0)
  let w := fun i : Fin p => if i∈S then (1:ℚ) else 0
  have hx (i : Fin p) : (G.degree (.inr i):ℚ)=(p:ℚ)-1+w i := by
    have h := (hi i).1
    change (G.degree (.inr i):ℚ)+1=p+w i at h
    linarith only [h]
  have hw : (∑ i,w i)=(S.card:ℚ) := by dsimp only [w]; rw [gatewayPairsPartial_gateway_sum_two_classes]; ring
  have hh : (∑ x,(G.degree x:ℚ))=2*(G.edgeFinset.card:ℚ) := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hh
  simp only [Fintype.sum_unique,hg,hx,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hw] at hh
  have hg' : G.degree (.inl default)=S.card := hg
  rw [hg'] at hh
  change (G.edgeFinset.card:ℚ)=_
  linarith only [hh]

private theorem gatewayPairsFinite_two_class_symmetric_off_diagonal_sum (p : ℕ) (S : Finset (Fin p)) (A B C : ℚ) :
    let k : ℚ := S.card
    let l := (p:ℚ)-k
    let F := fun i j : Fin p => if i=j then 0 else
      if i∈S then (if j∈S then A else C) else (if j∈S then C else B)
    (∑ i,∑ j,F i j)/2=k*(k-1)*A/2+l*(l-1)*B/2+k*l*C := by
  classical
  let k : ℚ := S.card
  let l := (p:ℚ)-k
  let F := fun i j : Fin p => if i=j then 0 else
      if i∈S then (if j∈S then A else C) else (if j∈S then C else B)
  have row (i : Fin p) : (∑ j,F i j)=if i∈S then (k-1)*A+l*C else k*C+(l-1)*B := by
    by_cases hi : i∈S
    · have h (j : Fin p) : F i j=(if j∈S then A else C)-(if j=i then A else 0) := by
        by_cases he : j=i
        · subst j; simp [F,hi]
        · simp [F,he,Ne.symm he,hi]
      simp only [h,sum_sub_distrib,Finset.sum_ite_eq',mem_univ,if_true,if_pos hi]
      rw [gatewayPairsPartial_gateway_sum_two_classes]; dsimp only [k,l]; ring
    · have h (j : Fin p) : F i j=(if j∈S then C else B)-(if j=i then B else 0) := by
        by_cases he : j=i
        · subst j; simp [F,hi]
        · simp [F,he,Ne.symm he,hi]
      simp only [h,sum_sub_distrib,Finset.sum_ite_eq',mem_univ,if_true,if_neg hi]
      rw [gatewayPairsPartial_gateway_sum_two_classes]; dsimp only [k,l]; ring
  change (∑ i,∑ j,F i j)/2=_
  simp_rw [row]
  rw [gatewayPairsPartial_gateway_sum_two_classes]; dsimp only [k,l]; ring

private theorem gatewayPairsPartial_gateway_dense_hitting_directions (p t k : ℚ)
    (hp : 16≤p) (ht : 0≤t) (htp : t≤2*p) (hk : 1≤k) (hkp : k≤p) :
    let e := p*(p-1)/2+k
    let T := 2*(e+t)
    let A := 1+p*(p-1)/k
    let B := A+(p-1)/k
    let a := T*(p+k)/(k*(p+1))-A
    let b := T*(p+k+1)/(k*p)-B
    let ab := T*(k+1)/(k*p)-(p-1)/k
    let ba := T*(k-1)/(k*(p+1))+(p-1)/k
    t≤e ∧ ba≤ab ∧ a-A≤2*(e-t+1) ∧ b-B≤2*(e-t+1) := by
  let e := p*(p-1)/2+k
  let T := 2*(e+t)
  let A := 1+p*(p-1)/k
  let B := A+(p-1)/k
  let rA := (p+k)/(k*(p+1))
  let rB := (p+k+1)/(k*p)
  have hp0 : 0<p := by linarith only [hp]
  have hp1 : 0<p+1 := by linarith only [hp]
  have hk0 : 0<k := by linarith only [hk]
  have hbig : 15*p≤p*(p-1) := by nlinarith only [mul_nonneg hp0.le (sub_nonneg.mpr hp)]
  have he : t≤e := by dsimp only [e]; linarith only [hbig,htp,hk,hp]
  have hT : 0≤T := by dsimp only [T]; linarith only [he,ht]
  have hT' : T≤2*p*(p-1) := by dsimp only [T,e]; linarith only [hbig,hkp,htp,hp0.le]
  have hvol : 2*T/p ≤ 2*(e-t+1) := by
    have h1 : T≤p*(p+5) := by dsimp only [T,e]; linarith only [htp,hkp]
    have h2 : p+5≤e-t+1 := by dsimp only [e]; linarith only [hbig,htp,hk,hp]
    exact (div_le_iff₀ hp0).2 (by linarith only [h1,mul_le_mul_of_nonneg_right h2 hp0.le])
  have rAB : rA≤rB := by
    have hid : (rB-rA)*(k*p*(p+1))=2*p+k+1 := by
      dsimp only [rA,rB]; field_simp [ne_of_gt hp0,ne_of_gt hk0,ne_of_gt hp1] <;> ring
    by_contra! h
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr h) (show 0<k*p*(p+1) by positivity)
    linarith only [hid,hneg,hp,hk]
  have rmax : rB≤1/k+2/p := by
    apply (div_le_iff₀ (mul_pos hk0 hp0)).2
    have hid : (1/k+2/p)*(k*p)=p+2*k := by field_simp [ne_of_gt hk0,ne_of_gt hp0] <;> ring
    linarith only [hid,hk]
  have db : A≤B := by dsimp only [B]; linarith only [div_nonneg (show 0≤p-1 by linarith only [hp]) hk0.le]
  have low : T*(1/k+2/p)-2*A ≤ 2*T/p := by
    have h := div_le_div_of_nonneg_right hT' hk0.le
    dsimp only [A]; simp only [div_eq_mul_inv] at h ⊢; linarith only [h]
  have ha := mul_le_mul_of_nonneg_left (rAB.trans rmax) hT
  have hb := mul_le_mul_of_nonneg_left rmax hT
  refine ⟨he,?_,?_,?_⟩
  · let ab := T*(k+1)/(k*p)-(p-1)/k
    let ba := T*(k-1)/(k*(p+1))+(p-1)/k
    change ba≤ab
    have hid : (ab-ba)*(k*p*(p+1))=p*(p-1)*(k-1)+2*(k+t)*(k+2*p+1) := by
      dsimp only [ab,ba,T,e]; field_simp [ne_of_gt hp0,ne_of_gt hk0,ne_of_gt hp1] <;> ring
    have hpos : 0≤p*(p-1)*(k-1)+2*(k+t)*(k+2*p+1) := by
      have hP : 0≤p-1 := by linarith only [hp]
      have hK : 0≤k-1 := sub_nonneg.mpr hk
      positivity
    by_contra! h
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr h) (show 0<k*p*(p+1) by positivity)
    linarith only [hid,hneg,hpos]
  · change T*(p+k)/(k*(p+1))-A-A ≤ 2*(e-t+1)
    change T*rA≤T*(1/k+2/p) at ha
    dsimp only [rA] at ha
    simp only [div_eq_mul_inv] at ha low hvol ⊢
    linarith only [ha,low,hvol]
  · change T*(p+k+1)/(k*p)-B-B ≤ 2*(e-t+1)
    dsimp only [rB] at hb
    simp only [div_eq_mul_inv] at hb low hvol ⊢
    linarith only [hb,db,low,hvol]

theorem simple_walk_partial_gateway_branch_description (p t : ℕ) (S : Finset (Fin p)) (hs : S.Nonempty)
    (hp : 16≤p) (ht : 1≤t) (htp : t≤2*p) :
    let I := simple_walk_hitting_time_index (tree_attach_pendant_path t (clique_with_partial_gateway S) (.inl ()))
    let f := partial_gateway_index_branch (p:ℚ) t S.card
    (∀ u v, f u v≤I) ∧ ∃ u v, f u v=I := by
  classical
  let G := clique_with_partial_gateway S
  let g : Unit ⊕ Fin p := .inl ()
  let A' := tree_attach_pendant_path t G g
  let I := simple_walk_hitting_time_index A'
  let H := fun x y : Unit ⊕ Fin p => simple_walk_mean_hit A' (.inr x) (.inr y)
  let W := fun x y => max (H x y) (H y x)
  let k : ℚ := S.card
  let l := (p:ℚ)-k
  let e := (p:ℚ)*(p-1)/2+k
  let T := 2*(e+t)
  let A := 1+(p:ℚ)*(p-1)/k
  let B := A+((p:ℚ)-1)/k
  let a := T*(p+k)/(k*(p+1))-A
  let b := T*(p+k+1)/(k*p)-B
  let ab := T*(k+1)/(k*p)-((p:ℚ)-1)/k
  let ba := T*(k-1)/(k*(p+1))+((p:ℚ)-1)/k
  have hT : (p:ℚ)*(p-1)+2*k+2*t=T := by dsimp only [T,e]; ring
  have hk : (1:ℚ)≤k := by dsimp only [k]; exact_mod_cast (show 1 ≤ S.card from card_pos.mpr hs)
  have hkp : k≤p := by dsimp only [k]; exact_mod_cast (show S.card≤p by simpa using S.card_le_univ)
  have he : (G.edgeFinset.card:ℚ)=e := gatewayPairsPartial_gateway_card_edges p S
  have hc := gatewayPairsClique_with_partial_gateway_connected S hs
  have hc' := (tree_attach_pendant_path_geometry t G hc g).1
  have self (x : Unit ⊕ Fin p) : H x x=0 := (simple_walk_mean_hit_dirichlet_rec A' (.inr x) hc').1
  obtain ⟨hroot,hclass⟩ := simple_walk_partial_gateway_two_class_hits p t S hs (by omega)
  try dsimp only at hroot hclass
  change ∀ i : Fin p, H (.inr i) g=(if i∈S then A else B) ∧
    H g (.inr i)=(if i∈S then ((p:ℚ)*(p-1)+2*k+2*t)*(p+k)/(k*(p+1))-A else
      ((p:ℚ)*(p-1)+2*k+2*t)*(p+k+1)/(k*p)-B) at hroot
  rw [hT] at hroot
  change ∀ i j : Fin p, i≠j → H (.inr i) (.inr j)=_ at hclass
  rw [hT] at hclass
  change ∀ i j : Fin p, i≠j → H (.inr i) (.inr j)=
    if i∈S then (if j∈S then T/(p+1) else ab) else (if j∈S then ba else T/p) at hclass
  obtain ⟨het,hba,ha,hb⟩ := gatewayPairsPartial_gateway_dense_hitting_directions (p:ℚ) t k (by exact_mod_cast hp)
    (by positivity) (by exact_mod_cast htp) hk hkp
  change (t:ℚ)≤e at het
  change ba≤ab at hba
  change a-A≤2*(e-t+1) at ha
  change b-B≤2*(e-t+1) at hb
  have hdir (x : Unit ⊕ Fin p) : H g x-H x g≤2*(e-t+1) := by
    rcases x with x|i
    · cases x; change H g g-H g g≤_; linarith only [het]
    · rw [(hroot i).1,(hroot i).2]
      by_cases hi : i∈S
      · simpa only [if_pos hi] using ha
      · simpa only [if_neg hi] using hb
  have mixed (i : Fin p) : W g (.inr i)=if i∈S then max A a else max B b := by
    dsimp only [W]; rw [(hroot i).1,(hroot i).2,max_comm]
    by_cases hi : i∈S <;> simp only [hi,if_true,if_false,a,b]
  have same (i j : Fin p) : W (.inr i) (.inr j)=if i=j then 0 else
      if i∈S then (if j∈S then T/(p+1) else ab) else (if j∈S then ab else T/p) := by
    by_cases hi : i=j
    · subst j; simp [W,self]
    · simp only [W,hclass i j hi,hclass j i (Ne.symm hi),if_neg hi]
      by_cases h₁ : i∈S <;> by_cases h₂ : j∈S <;>
        simp only [h₁,h₂,if_true,if_false,max_self,max_eq_left hba,max_eq_right hba]
  have hcl := gatewayPairsFinite_two_class_symmetric_off_diagonal_sum p S (T/(p+1)) (T/p) ab
  change (∑ i : Fin p, ∑ j : Fin p, _)/2=k*(k-1)*(T/(p+1))/2+l*(l-1)*(T/p)/2+k*l*ab at hcl
  have hcore : (∑ x,∑ y,W x y)/2=k*max A a+l*max B b+
      k*(k-1)*(T/(p+1))/2+l*(l-1)*(T/p)/2+k*l*ab := by
    rw [finite_symmetric_sum_sum_type W (fun _ _ => max_comm _ _)]
    simp only [Fintype.sum_unique]
    change W g g/2+(∑ i : Fin p, ∑ j : Fin p,W (.inr i) (.inr j))/2+(∑ i : Fin p,W g (.inr i))=_
    rw [show W g g=0 by simp [W,self]]
    simp_rw [same,mixed]
    rw [hcl,gatewayPairsPartial_gateway_sum_two_classes]
    change 0/2+_+(k*max A a+l*max B b)=_
    ring
  have hsum : (∑ x : Unit ⊕ Fin p, H x g)=k*A+l*B := by
    rw [Fintype.sum_sum_type]; simp only [Fintype.sum_unique]
    change H g g+(∑ i : Fin p,H (.inr i) g)=_
    rw [self,zero_add]
    simp_rw [fun i => (hroot i).1]
    exact gatewayPairsPartial_gateway_sum_two_classes S A B
  have form := simple_walk_dense_pendant_index_formula G g t hc
    (by have h : (t:ℚ)≤(G.edgeFinset.card:ℚ) := by rw [he]; exact het
        exact_mod_cast h)
    (fun x => by change H g x-H x g≤_; rw [he]; exact hdir x)
  change I=(∑ x,∑ y,W x y)/2+_+(t:ℚ)*(∑ x,H x g)+_ at form
  rw [hcore,hsum,he,Fintype.card_sum,Fintype.card_fin,Fintype.card_unique,Nat.cast_add,Nat.cast_one] at form
  let f := partial_gateway_index_branch (p:ℚ) t S.card
  have gap (u v : Bool) : I-f u v=k*(max A a-(if u then a else A))+l*(max B b-(if v then b else B)) := by
    rw [form]
    dsimp only [f,partial_gateway_index_branch,T,e,l,k,a,b,ab,A,B]
    ring
  have lk : 0≤l := sub_nonneg.mpr hkp
  change (∀ u v : Bool, f u v≤I) ∧ ∃ u v : Bool, f u v=I
  constructor
  · intro u v
    have h₁ : (if u then a else A) ≤ max A a := by cases u <;> first | exact le_max_left _ _ | exact le_max_right _ _
    have h₂ : (if v then b else B) ≤ max B b := by cases v <;> first | exact le_max_left _ _ | exact le_max_right _ _
    linarith only [gap u v,mul_nonneg (show 0≤k by linarith only [hk]) (sub_nonneg.mpr h₁),
      mul_nonneg lk (sub_nonneg.mpr h₂)]
  · refine ⟨decide (A≤a),decide (B≤b),?_⟩
    have h := gap (decide (A≤a)) (decide (B≤b))
    have choose (x y : ℚ) : (if decide (x≤y) then y else x)=max x y := by
      by_cases heq : x≤y
      · simp [heq,max_eq_right heq]
      · simp [heq,max_eq_left (le_of_not_ge heq)]
    rw [choose,choose,sub_self,sub_self,mul_zero,mul_zero,add_zero] at h
    exact (sub_eq_zero.mp h).symm
