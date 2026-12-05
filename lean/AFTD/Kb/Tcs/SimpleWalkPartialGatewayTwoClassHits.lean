import AFTD.Prelude
import AFTD.Kb.Tcs.CliqueWithPartialGateway
import AFTD.Kb.Tcs.PartialGatewayLaplacianRows
import AFTD.Kb.Tcs.SimpleWalkPendantCoreLaplacian
import AFTD.Kb.Tcs.GroundedLaplacianZeroSolution
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F

/-!
# simple_walk_partial_gateway_two_class_hits

Topic: graphs   Node: 7d26e085587e

Provenance: helper lemma. Fixed-size path-complete structures, https://arxiv.org/html/2411.13439v1, section 4, studied here for the different hitting-time index in arXiv:2611.34295, section 3.

Evaluate every directed core hitting time on the two classes of clique vertices, depending on whether each is joined to the gateway.
-/

open Finset

private theorem gatewayColumnClique_with_partial_gateway_connected {p : ℕ} (S : Finset (Fin p)) (hs : S.Nonempty) :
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

private theorem gatewayColumnPartial_gateway_sum_two_classes {p : ℕ} (S : Finset (Fin p)) (a b : ℚ) :
    (∑ x : Fin p, if x∈S then a else b)=(S.card:ℚ)*a+((p:ℚ)-S.card)*b := by
  classical
  rw [← S.sum_add_sum_compl (fun x => if x∈S then a else b)]
  have hh : (∑ x∈S, if x∈S then a else b)=∑ _x∈S,a := sum_congr rfl fun x hx => if_pos hx
  have hh' : (∑ x∈Sᶜ, if x∈S then a else b)=∑ _x∈Sᶜ,b :=
    sum_congr rfl fun x hx => if_neg (mem_compl.mp hx)
  rw [hh,hh']
  have hs : S.card ≤ p := by simpa only [Fintype.card_fin] using S.card_le_univ
  simp only [sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,Nat.cast_sub hs]

private theorem gatewayColumnGatewayGroundedSolution {p : ℕ} (S : Finset (Fin p)) (hs : S.Nonempty) (b : Fin p → ℚ) :
    let w := fun i : Fin p => if i∈S then (1:ℚ) else 0
    let u := fun i : Fin p => 1/((p:ℚ)+w i)
    let W := (p:ℚ)*(p+1)/(S.card:ℚ)*∑ i,u i*b i
    let f := fun i => u i*(b i+W)
    (∑ i, f i)=W ∧ (∀ i, ((p:ℚ)+w i)*f i-W=b i) ∧ (∑ i∈S,f i)=∑ i,b i := by
  classical
  let w := fun i : Fin p => if i∈S then (1:ℚ) else 0
  let u := fun i : Fin p => 1/((p:ℚ)+w i)
  let h := ∑ i,u i*b i
  let k : ℚ := S.card
  let c : ℚ := (p:ℚ)*(p+1)/k
  let W := c*h
  let f := fun i => u i*(b i+W)
  change (∑ i, f i)=W ∧ (∀ i, ((p:ℚ)+w i)*f i-W=b i) ∧ (∑ i∈S,f i)=∑ i,b i
  obtain ⟨r,hr⟩ := hs
  have hp : (0:ℚ)<p := by exact_mod_cast (Nat.zero_lt_of_lt r.isLt)
  have hk : (0:ℚ)<k := by dsimp only [k]; exact_mod_cast (Finset.card_pos.mpr ⟨r,hr⟩)
  have hp1 : (0:ℚ)<p+1 := by positivity
  have hui (i : Fin p) : u i=if i∈S then 1/((p:ℚ)+1) else 1/(p:ℚ) := by
    by_cases hi : i∈S <;> simp [u,w,hi]
  have hsum : 1+(∑ i,u i)*c=c := by
    simp_rw [hui]
    rw [gatewayColumnPartial_gateway_sum_two_classes]
    change 1+(k*(1/((p:ℚ)+1))+((p:ℚ)-k)*(1/(p:ℚ)))*c=c
    dsimp only [c]; field_simp [ne_of_gt hp,ne_of_gt hp1,ne_of_gt hk] <;> ring
  have hF : (∑ i, f i)=W := by
    dsimp only [f]
    simp only [mul_add,sum_add_distrib,← Finset.sum_mul]
    change h+(∑ i, u i)*W=W
    have hh := congrArg (fun z : ℚ => z*h) hsum
    dsimp only [W]; linarith only [hh]
  have hrow (i : Fin p) : ((p:ℚ)+w i)*f i-W=b i := by
    have hi : 0<((p:ℚ)+w i) := by by_cases hmem : i∈S <;> simp only [w,hmem,if_true,if_false,add_zero] <;> linarith only [hp]
    dsimp only [f,u]; field_simp [ne_of_gt hi] <;> ring
  refine ⟨hF,hrow,?_⟩
  have hh := congrArg (fun g : Fin p → ℚ => ∑ i,g i) (funext hrow)
  have hw (i : Fin p) : w i*f i=if i∈S then f i else 0 := by by_cases he : i∈S <;> simp [w,he]
  change (∑ i,(((p:ℚ)+w i)*f i-W))=∑ i,b i at hh
  simp only [add_mul,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,hw,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,hF,← sum_filter,filter_mem_eq_inter,univ_inter] at hh
  linarith only [hh]

private theorem gatewayColumnSimple_walk_partial_clique_gateway_core_profile (p t : ℕ) (S : Finset (Fin p)) (hs : S.Nonempty)
    (ht : 0<t) (x y : Unit ⊕ Fin p) :
    let G := clique_with_partial_gateway S
    let A := tree_attach_pendant_path t G (.inl ())
    let w := fun i : Fin p => if i∈S then (1:ℚ) else 0
    let u := fun i : Fin p => 1/((p:ℚ)+w i)
    let total := (p:ℚ)*(p-1)+2*(S.card:ℚ)+2*t
    let b := fun i : Fin p => (p:ℚ)-1+w i-(if (Sum.inr i : Unit ⊕ Fin p)=y then total else 0)
    let W := (p:ℚ)*(p+1)/(S.card:ℚ)*∑ i,u i*b i
    let F : Unit ⊕ Fin p → ℚ := Sum.elim (fun _ => 0) (fun i => u i*(b i+W))
    simple_walk_mean_hit A (.inr x) (.inr y)=F x-F y := by
  classical
  let G := clique_with_partial_gateway S
  let g : Unit ⊕ Fin p := .inl ()
  let A := tree_attach_pendant_path t G g
  let w := fun i : Fin p => if i∈S then (1:ℚ) else 0
  let u := fun i : Fin p => 1/((p:ℚ)+w i)
  let total := (p:ℚ)*(p-1)+2*(S.card:ℚ)+2*t
  let b := fun i : Fin p => (p:ℚ)-1+w i-(if (Sum.inr i : Unit ⊕ Fin p)=y then total else 0)
  let W := (p:ℚ)*(p+1)/(S.card:ℚ)*∑ i,u i*b i
  let F : Unit ⊕ Fin p → ℚ := Sum.elim (fun _ => 0) (fun i => u i*(b i+W))
  let H := fun z : Unit ⊕ Fin p => simple_walk_mean_hit A (.inr z) (.inr y)
  let L := fun (f : Unit ⊕ Fin p → ℚ) z => (G.degree z:ℚ)*f z-∑ a∈G.neighborFinset z, f a
  have hc := gatewayColumnClique_with_partial_gateway_connected S hs
  have hA := (tree_attach_pendant_path_geometry t G hc g).1
  obtain ⟨hsum,hrow,hS⟩ := gatewayColumnGatewayGroundedSolution S hs b
  change (∑ i, F (.inr i))=W at hsum
  change ∀ i, ((p:ℚ)+w i)*F (.inr i)-W=b i at hrow
  change (∑ i∈S, F (.inr i))=∑ i,b i at hS
  obtain ⟨hdeg,hgate,hinside⟩ := partial_gateway_laplacian_rows p S F
  change G.degree g=S.card at hdeg
  change L F g=(S.card:ℚ)*F g-(∑ i∈S,F (.inr i)) at hgate
  have hFg : F g=0 := rfl
  have hLF (z : Unit ⊕ Fin p) (hz : z≠y) : L F z=(G.degree z:ℚ)+(if z=g then 2*(t:ℚ) else 0) := by
    rcases z with z|i
    · cases z
      rcases y with v|j
      · cases v; exact (hz rfl).elim
      · have hsumW : (∑ i,w i)=(S.card:ℚ) := by dsimp only [w]; rw [gatewayColumnPartial_gateway_sum_two_classes]; ring
        have hb : (∑ i,b i)=(p:ℚ)*(p-1)+(S.card:ℚ)-total := by
          dsimp only [b]
          simp only [Sum.inr.injEq,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
            nsmul_eq_mul,Finset.sum_ite_eq',mem_univ,if_true,hsumW]; ring
        change L F g=(G.degree g:ℚ)+(if g=g then 2*(t:ℚ) else 0)
        rw [hgate,hFg,mul_zero,zero_sub,hS,hb,hdeg,if_pos rfl]
        dsimp only [total]; ring
    · obtain ⟨hd,hi⟩ := hinside i
      change (G.degree (.inr i):ℚ)+1=p+w i at hd
      change L F (.inr i)=((p:ℚ)+w i)*F (.inr i)-(∑ j,F (.inr j))-w i*F g at hi
      rw [hsum,hFg,mul_zero,sub_zero,hrow] at hi
      simp only [b,if_neg hz,sub_zero] at hi
      change L F (.inr i)=(G.degree (.inr i):ℚ)+(if (Sum.inr i : Unit ⊕ Fin p)=.inl () then 2*(t:ℚ) else 0)
      simp only [reduceCtorEq,if_false,add_zero]; linarith only [hd,hi]
  have hy : H y=0 := (simple_walk_mean_hit_dirichlet_rec A (.inr y) hA).1
  have hzero := grounded_laplacian_zero_solution G y (fun z => H z-F z+F y) hc
    (by simp only [hy,zero_sub,neg_add_cancel]) (by
      intro z hz
      have hh : L H z=(G.degree z:ℚ)+(if z=g then 2*(t:ℚ) else 0) :=
        simple_walk_pendant_core_laplacian t G g y z ht hc hz
      have hf := hLF z hz
      dsimp only [L] at hh hf
      rw [sum_add_distrib,sum_sub_distrib,sum_const,SimpleGraph.card_neighborFinset_eq_degree,nsmul_eq_mul]
      linarith only [hh,hf]) x
  change H x=F x-F y
  linarith only [hzero]

private theorem gatewayColumnSimple_walk_partial_gateway_kernel_columns (p t : ℕ) (S : Finset (Fin p)) (hs : S.Nonempty) (ht : 0<t) :
    let G := clique_with_partial_gateway S
    let g : Unit ⊕ Fin p := .inl ()
    let H := fun x y : Unit ⊕ Fin p => simple_walk_mean_hit (tree_attach_pendant_path t G g) (.inr x) (.inr y)
    let w := fun i : Fin p => if i∈S then (1:ℚ) else 0
    let u := fun i : Fin p => 1/((p:ℚ)+w i)
    let c := (p:ℚ)*(p+1)/(S.card:ℚ)
    let T := (p:ℚ)*(p-1)+2*(S.card:ℚ)+2*t
    let A := fun i => 1+c*u i*((p:ℚ)-1)
    (∀ i, H (.inr i) g=A i ∧ H g (.inr i)=T*(u i+c*(u i)^2)-A i) ∧
    ∀ i j, i≠j → H (.inr i) (.inr j)=A i-A j+T*u j*(1+c*(u j-u i)) := by
  classical
  let G := clique_with_partial_gateway S
  let g : Unit ⊕ Fin p := .inl ()
  let H := fun x y : Unit ⊕ Fin p => simple_walk_mean_hit (tree_attach_pendant_path t G g) (.inr x) (.inr y)
  let w := fun i : Fin p => if i∈S then (1:ℚ) else 0
  let u := fun i : Fin p => 1/((p:ℚ)+w i)
  let c := (p:ℚ)*(p+1)/(S.card:ℚ)
  let T := (p:ℚ)*(p-1)+2*(S.card:ℚ)+2*t
  let A := fun i => 1+c*u i*((p:ℚ)-1)
  let b := fun (y : Unit ⊕ Fin p) (i : Fin p) =>
    (p:ℚ)-1+w i-(if (Sum.inr i : Unit ⊕ Fin p)=y then T else 0)
  let W := fun y => c*∑ i,u i*b y i
  let F := fun (y : Unit ⊕ Fin p) => Sum.elim (fun _ : Unit => (0:ℚ)) (fun i => u i*(b y i+W y))
  have generic (x y : Unit ⊕ Fin p) : H x y=F y x-F y y :=
    gatewayColumnSimple_walk_partial_clique_gateway_core_profile p t S hs ht x y
  obtain ⟨r,hr⟩ := hs
  have hp : (0:ℚ)<p := by exact_mod_cast (Nat.zero_lt_of_lt r.isLt)
  have hk : (0:ℚ)<S.card := by exact_mod_cast (card_pos.mpr ⟨r,hr⟩)
  have h0 (i : Fin p) : (0:ℚ)<p+w i := by by_cases h : i∈S <;> dsimp only [w] <;> simp only [h,if_true,if_false] <;> positivity
  have div (i : Fin p) : u i*((p:ℚ)+w i)=1 := by dsimp only [u]; field_simp [ne_of_gt (h0 i)]
  have b0 (i : Fin p) : u i*((p:ℚ)-1+w i)=1-u i := by linarith only [div i]
  have us (i : Fin p) : u i=if i∈S then 1/((p:ℚ)+1) else 1/(p:ℚ) := by by_cases h : i∈S <;> simp [u,w,h]
  have sumu : (∑ i,u i)=(S.card:ℚ)/((p:ℚ)+1)+((p:ℚ)-S.card)/p := by
    simp_rw [us]
    rw [gatewayColumnPartial_gateway_sum_two_classes]
    ring
  have w₀ : W g=c*((p:ℚ)-1)+1 := by
    change c*(∑ i, u i*((p:ℚ)-1+w i-(if (Sum.inr i : Unit ⊕ Fin p)=.inl () then T else 0)))=_
    simp only [reduceCtorEq,if_false,sub_zero,b0,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,sumu]
    dsimp only [c]; field_simp [ne_of_gt hp,ne_of_gt hk,ne_of_gt (show (0:ℚ)<p+1 by positivity)] <;> ring
  have wg (i : Fin p) : F g (.inr i)=A i := by
    change u i*(b g i+W g)=A i
    rw [w₀]
    change u i*((p:ℚ)-1+w i-(if (Sum.inr i : Unit ⊕ Fin p)=.inl () then T else 0)+(c*((p:ℚ)-1)+1))=_
    simp only [reduceCtorEq,if_false,sub_zero]
    dsimp only [A]; linarith only [div i]
  have wj (j : Fin p) : W (.inr j)=W g-c*u j*T := by
    have bm (i : Fin p) : u i*b (.inr j) i=u i*b g i-(if i=j then u i*T else 0) := by
      by_cases h : i=j <;> simp [b,g,h,mul_sub]
    dsimp only [W]; simp_rw [bm]
    rw [sum_sub_distrib]
    simp only [Finset.sum_ite_eq',mem_univ,if_true]; ring
  have fj (j i : Fin p) : F (.inr j) (.inr i)=A i-(if i=j then u i*T else 0)-c*u i*u j*T := by
    change u i*(b (.inr j) i+W (.inr j))=_
    rw [wj,← wg i]
    change _=u i*(b g i+W g)-_-_
    by_cases h : i=j <;> simp [b,g,h] <;> ring
  change (∀ i, H (.inr i) g=A i ∧ H g (.inr i)=T*(u i+c*(u i)^2)-A i) ∧ _
  constructor
  · intro i
    rw [generic,generic,wg,fj]
    change A i-0=A i ∧ 0-_=_
    simp only [ite_true]; constructor <;> ring
  · intro i j h
    change H (.inr i) (.inr j)=A i-A j+T*u j*(1+c*(u j-u i))
    rw [generic,fj,fj,if_neg h,if_pos rfl]
    ring

theorem simple_walk_partial_gateway_two_class_hits (p t : ℕ) (S : Finset (Fin p)) (hs : S.Nonempty) (ht : 0<t) :
    let G := clique_with_partial_gateway S
    let g : Unit ⊕ Fin p := .inl ()
    let H := fun x y : Unit ⊕ Fin p => simple_walk_mean_hit (tree_attach_pendant_path t G g) (.inr x) (.inr y)
    let k : ℚ := S.card
    let T := (p:ℚ)*(p-1)+2*k+2*t
    let A := 1+(p:ℚ)*(p-1)/k
    let B := A+((p:ℚ)-1)/k
    let a := T*(p+k)/(k*(p+1))-A
    let b := T*(p+k+1)/(k*p)-B
    let ab := T*(k+1)/(k*p)-((p:ℚ)-1)/k
    let ba := T*(k-1)/(k*(p+1))+((p:ℚ)-1)/k
    (∀ i, H (.inr i) g=(if i∈S then A else B) ∧ H g (.inr i)=(if i∈S then a else b)) ∧
    (∀ i j, i≠j → H (.inr i) (.inr j)=
      if i∈S then (if j∈S then T/(p+1) else ab) else (if j∈S then ba else T/p)) := by
  classical
  have hk : (0:ℚ)<S.card := by exact_mod_cast card_pos.mpr hs
  obtain ⟨r,_⟩ := hs
  have hp : (0:ℚ)<p := by exact_mod_cast (Nat.zero_lt_of_lt r.isLt)
  have h1 : (0:ℚ)<p+1 := by positivity
  obtain ⟨hroot,hpair⟩ := gatewayColumnSimple_walk_partial_gateway_kernel_columns p t S (card_pos.mp (by exact_mod_cast hk)) ht
  constructor
  · intro i
    obtain ⟨h₁,h₂⟩ := hroot i
    rw [h₁,h₂]
    by_cases hi : i∈S <;> simp only [hi,if_true,if_false,add_zero] <;>
      constructor <;> field_simp [ne_of_gt hp,ne_of_gt hk,ne_of_gt h1] <;> ring
  · intro i j h
    rw [hpair i j h]
    by_cases hi : i∈S <;> by_cases hj : j∈S <;>
      simp only [hi,hj,if_true,if_false,add_zero] <;>
      field_simp [ne_of_gt hp,ne_of_gt hk,ne_of_gt h1] <;> ring
