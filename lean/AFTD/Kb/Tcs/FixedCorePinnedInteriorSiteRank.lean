import AFTD.Prelude
import AFTD.Kb.Tcs.PlantedTerminalSupersetTokenReconstruction
import AFTD.Kb.Tcs.ReducedCorePlantedMarkedTipOrbitRank
import AFTD.Kb.Tcs.FixedCoreRegularInteriorReconstruction
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.ReducedCoreRootedPolynomialReconstruction
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# fixed_core_pinned_interior_site_rank

Topic: graphs   Node: 25612567dc64

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

Fix an oriented edge of any unit tree. On its forward side, the ordinary planted terminal-subset span polynomial with one additional forced interior site has independent orbit columns for weights invariant under automorphisms fixing the parent, including every pattern of unary chains.
-/

open Finset Polynomial SaturatedSide
namespace StoppedDescent
noncomputable def constQ (b : ℚ) : Code := Polynomial.C (Polynomial.C b)
def follows {W : Type*} (stop : W → Prop) (q : W → Code) (step : W → W) (w : W) : List Code → Prop
  | [] => stop w
  | x::xs => ¬stop w ∧ q (step w)=x ∧ follows stop q step (step w) xs

open Classical in
theorem paths {I W : Type*} [DecidableEq I] (q d : W → Code) (step : W → W) (stop : W → Prop)
    (K : Code → Code) (C₀ : Code)
    (prime : ∀ w,Prime (q w)) (norm : ∀ w,(q w).eval 1=1)
    (ev : ∀ w,(d w).eval 1=0) (dg : ∀ w,(d w).natDegree≤(q w).natDegree)
    (atom : ∀ w,((d w).eval 0).eval 0=1) (root : ∀ w,stop w → d w=C₀)
    (rec : ∀ w,¬stop w → (d w-C₀)*q (step w)=K (q w)*d (step w))
    (nz : ∀ w,K (q w)≠0) (s : Finset I) (w : I → W) (b : I → ℚ) (Q : Code)
    (same : ∀ i∈s,q (w i)=Q) (zero_ : ∑ i∈s,constQ (b i)*d (w i)=0)
    (L : List Code) : ∑ i∈s.filter (fun i => follows stop q step (w i) L),b i=0 := by
  classical
  have weightSum (s' : Finset I) (w' : I → W) (h : ∑ i∈s',constQ (b i)*d (w' i)=0) :
      ∑ i∈s',b i=0 := by
    have val := congrArg (fun P : Code => (P.eval 0).eval 0) h
    simpa only [eval_finsetSum,eval_mul,constQ,eval_C,atom,mul_one,eval_zero] using val
  have all_ := weightSum s w zero_
  let T := s.filter (fun i => ¬stop (w i))
  let Z := s.filter (fun i => stop (w i))
  have diff : (∑ i∈s,constQ (b i)*(d (w i)-C₀))=0 := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul]
    have c0 : ∑ i∈s,constQ (b i)=0 := by simp only [constQ,←map_sum,all_,map_zero]
    rw [zero_,c0,zero_mul,sub_zero]
  have inner : (∑ i∈T,constQ (b i)*(d (w i)-C₀))=0 := by
    rw [←diff]
    dsimp only [T]; rw [sum_filter]
    apply sum_congr rfl; intro i _
    by_cases z : stop (w i)
    · simp [z,root _ z]
    · simp [z]
  have child (x : Code) : (∑ i∈T.filter (fun i => q (step (w i))=x),constQ (b i)*d (step (w i)))=0 := by
    by_cases ne : T.Nonempty
    · obtain ⟨j,hj⟩ := ne
      apply RootMarkedDescent.classes T (fun i => q (step (w i))) _ (fun i => constQ (b i)*(d (w i)-C₀)) (K Q)
      · exact same j (mem_filter.mp hj).1 ▸ nz (w j)
      · exact fun _ _ => prime _
      · exact fun _ _ => norm _
      · intro i _; simp [ev]
      · intro i _; exact (natDegree_C_mul_le ..).trans (dg _)
      · intro i hi
        rw [mul_assoc,rec _ (mem_filter.mp hi).2,same i (mem_filter.mp hi).1]
        ring
      · exact inner
    · rw [not_nonempty_iff_eq_empty.mp ne,filter_empty,sum_empty]
  cases L with
  | nil =>
    have tot : ∑ i∈T,b i=0 := by
      rw [←sum_fiberwise_of_maps_to (t:=T.image (fun i => q (step (w i)))) (fun i hi => mem_image_of_mem _ hi) b]
      exact sum_eq_zero (fun x _ => weightSum _ (fun i => step (w i)) (child x))
    have part := sum_filter_add_sum_filter_not s (fun i => stop (w i)) b
    change (∑ i∈Z,b i)+(∑ i∈T,b i)=_ at part
    rw [all_,tot,add_zero] at part
    exact part
  | cons y ys =>
    let U := T.filter (fun i => q (step (w i))=y)
    have ee : s.filter (fun i => follows stop q step (w i) (y::ys))=
        U.filter (fun i => follows stop q step (step (w i)) ys) := by
      ext i
      rw [mem_filter,mem_filter]
      change _ ↔ (i∈T.filter (fun j => q (step (w j))=y)) ∧ _
      rw [mem_filter]
      change _ ↔ ((i∈s.filter (fun j => ¬stop (w j))) ∧ _) ∧ _
      rw [mem_filter]
      change _ ∧ (¬stop (w i) ∧ _ ∧ _) ↔ _
      tauto
    rw [ee]
    exact paths q d step stop K C₀ prime norm ev dg atom root rec nz U (fun i => step (w i)) b y (fun i hi => (mem_filter.mp hi).2) (child y) ys
termination_by L.length
end StoppedDescent

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry
namespace MarkedSites
variable {v : ℕ}
structure Located (G : SimpleGraph (V v)) [DecidableRel G.Adj] where
  c : V v
  p : V v
  edge : G.Adj c p
  x : V v
  within : x∈side G c p
  interior : x∉tips G

variable (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)

noncomputable def base (s : Located G) := port G (tips G) s.c s.p
noncomputable def augmented (s : Located G) := port G (insert s.x (tips G)) s.c s.p
noncomputable def response (s : Located G) := augmented G s-X*base G s
noncomputable def z : Code := term 0 1
noncomputable def startValue : Code := (X-1)*(z-1)
noncomputable def kernel (q : Code) := q-1+z
def stopped (s : Located G) := s.x=s.p

theorem choiceChild (ht : G.IsTree) (s : Located G) (run : ¬stopped G s) :
    ∃ u∈childSet G s.c s.p,s.x∈side G s.p u := by
  have hx := s.within
  rw [children_partition G ht s.edge] at hx
  exact mem_biUnion.mp ((mem_insert.mp hx).resolve_left run)

open Classical in
noncomputable def next (s : Located G) : Located G :=
  if h : stopped G s then s else
    let u:=(choiceChild G ht s h).choose
    let sel:=(choiceChild G ht s h).choose_spec
    ⟨s.p,u,(G.mem_neighborFinset s.p u).mp (mem_erase.mp sel.1).2,s.x,sel.2,s.interior⟩

theorem shrinking (s : Located G) (r : ¬stopped G s) :
    (side G (next G ht s).c (next G ht s).p).card<(side G s.c s.p).card := by
  simp only [next,dif_neg r]
  exact child_lt G ht s.edge (choiceChild G ht s r).choose_spec.1

theorem off_site (A : Finset (V v)) {c p x : V v} (miss : x∉side G c p) :
    port G (insert x A) c p=port G A c p := by
  have eq : localSet G (insert x A) c p=localSet G A c p := by
    ext y
    by_cases h : y=x
    · subst y; simp [localSet,miss]
    · simp [localSet,h]
  unfold port
  rw [eq]

theorem at_root (ht : G.IsTree) (s : Located G) (stop : stopped G s) : response G s=startValue := by
  have xp : s.x=s.p:=stop
  have miss : s.p∉tips G:=xp ▸ s.interior
  have eq : (∏ u∈childSet G s.c s.p,port G (insert s.x (tips G)) s.p u)=∏ u∈childSet G s.c s.p,port G (tips G) s.p u := by
    apply prod_congr rfl
    intro u _
    exact off_site G _ (by simp [xp,mem_side])
  unfold response augmented base startValue
  rw [recurrence G ht _ s.edge,recurrence G ht _ s.edge,eq,if_neg miss,if_pos (mem_insert.mpr (Or.inl xp.symm))]
  dsimp only [z]
  ring

theorem recursive (s : Located G) (run : ¬stopped G s) :
    (response G s-startValue)*base G (next G ht s)=kernel (base G s)*response G (next G ht s) := by
  classical
  let N:=childSet G s.c s.p
  let u:=(choiceChild G ht s run).choose
  have hu : u∈N:=(choiceChild G ht s run).choose_spec.1
  have hx : s.x∈side G s.p u:=(choiceChild G ht s run).choose_spec.2
  let Q:=port G (tips G) s.p
  let R:=port G (insert s.x (tips G)) s.p
  have adj (j) (hj : j∈N) := (G.mem_neighborFinset s.p j).mp (mem_erase.mp hj).2
  have same : ∏ j∈N.erase u,R j=∏ j∈N.erase u,Q j := by
    apply prod_congr rfl
    intro j hj
    have ds:=child_disjoint G ht (adj j (mem_of_mem_erase hj)) (adj u hu) (ne_of_mem_erase hj)
    exact off_site G _ (fun hy => Finset.disjoint_left.mp ds hy hx)
  have root_ : (s.p∈insert s.x (tips G)) ↔ s.p∈tips G := by simp [Ne.symm (show s.x≠s.p from run)]
  have qn : base G (next G ht s)=Q u := by simp only [base,next,dif_neg run,Q,u]
  have rn : augmented G (next G ht s)=R u := by simp only [augmented,next,dif_neg run,R,u]
  have qs : base G s=1+z*((if s.p∈tips G then X else 1)*(Q u*(∏ j∈N.erase u,Q j))-1) := by
    rw [mul_prod_erase N Q hu]; exact recurrence G ht _ s.edge
  have rs : augmented G s=1+z*((if s.p∈tips G then X else 1)*(R u*(∏ j∈N.erase u,Q j))-1) := by
    rw [←same,mul_prod_erase N R hu]
    by_cases hp : s.p∈tips G <;> simpa only [augmented,z,N,R,root_,hp,if_true,if_false] using recurrence G ht (insert s.x (tips G)) s.edge
  unfold response kernel startValue
  rw [qn,rn,qs,rs]
  ring

theorem atom_response (ht : G.IsTree) (s : Located G) : ((response G s).eval 0).eval 0=1 := by
  simp only [response,eval_sub,eval_mul,eval_X,zero_mul,sub_zero,augmented]
  exact atom_code G ht _ s.edge

theorem kernel_ne (s : Located G) : kernel (base G s)≠0 := by
  intro h; have e:=congrArg (fun F : Code => F.eval 1) h
  simp [kernel,base,port_norm,z,term] at e

theorem degree_bound (ht : G.IsTree) (s : Located G) : (response G s).natDegree≤(base G s).natDegree := by
  have pos : 0<(base G s).natDegree := by
    unfold base port
    rw [PlantedSpan.degree]
    exact card_pos.mpr (nonempty G ht Subset.rfl s.edge)
  have cd : startValue.natDegree≤1 := by
    have hz : (z-1 : Code)=Polynomial.C (X-1) := by simp [term,z]
    have xf : (X-1 : Code).natDegree=1 := by simpa using natDegree_X_sub_C (1 : ℚ[X])
    unfold startValue; rw [hz]; exact (natDegree_mul_le ..).trans (by rw [xf,natDegree_C])
  by_cases run : stopped G s
  · rw [at_root G ht s run]; omega
  · let j:=next G ht s
    have ih := degree_bound ht j
    have nz : base G j ≠ 0 := (port_prime G ht Subset.rfl j.edge).ne_zero
    have kd : (kernel (base G s)).natDegree≤(base G s).natDegree := by
      unfold kernel
      apply (natDegree_add_le ..).trans
      refine max_le ((natDegree_sub_le ..).trans ?_) ?_
      · simp
      · simp [z,term]
    have rec_ := recursive G ht s run
    by_contra hh
    have gt : startValue.natDegree<(response G s).natDegree := by omega
    have nd : response G s-startValue≠0 := by
      intro he; have h:=congrArg Polynomial.natDegree (sub_eq_zero.mp he); omega
    have eq := congrArg Polynomial.natDegree rec_
    change ((response G s-startValue)*base G j).natDegree=(kernel (base G s)*response G j).natDegree at eq
    rw [natDegree_mul nd nz,natDegree_sub_eq_left_of_natDegree_lt gt] at eq
    have lim : (kernel (base G s)*response G j).natDegree≤(kernel (base G s)).natDegree+(response G j).natDegree := natDegree_mul_le
    omega
termination_by (side G s.c s.p).card
decreasing_by exact shrinking G ht s run

end MarkedSites

open Finset SimpleGraph Polynomial SaturatedSide OrientedTreeSide
namespace MarkedSites
variable {v : ℕ} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
noncomputable abbrev traces := StoppedDescent.follows (stopped G) (base G) (next G ht)
theorem has_trace (s : Located G) : ∃ L,traces G ht s L := by
  by_cases h : stopped G s
  · exact ⟨[],h⟩
  · obtain ⟨L,hL⟩ := has_trace (next G ht s)
    exact ⟨base G (next G ht s)::L,h,rfl,hL⟩
termination_by (side G s.c s.p).card
decreasing_by exact shrinking G ht s h

theorem equal_response {L : List Code} {s t : Located G} (qs : base G s=base G t)
    (hs : traces G ht s L) (hw : traces G ht t L) : response G s=response G t := by
  induction L generalizing s t with
  | nil => exact (at_root G ht s hs).trans (at_root G ht t hw).symm
  | cons q L ih =>
    obtain ⟨sr,sq,sl⟩:=hs
    obtain ⟨tr,tq,tl⟩:=hw
    have congr_:=ih (sq.trans tq.symm) sl tl
    have a:=recursive G ht s sr
    have b:=recursive G ht t tr
    rw [qs,congr_,sq] at a
    rw [tq] at b
    have nz:q≠0:=sq ▸ (port_prime G ht Subset.rfl (next G ht s).edge).ne_zero
    exact sub_left_inj.mp (mul_right_cancel₀ nz (a.trans b.symm))

private theorem rooted_global {v} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (a b : V v → ℕ)
    {p t : V v} (M : ReducedPaint.Match G a b univ univ p t) :
    ∃ e : G ≃g G,e p=t ∧ ∀ x,a x=b (e x) := by
  classical
  have sur (y : V v) : ∃ x,M.run x=y := by
    have h : y∈univ.image M.run := by rw [M.image]; exact mem_univ y
    obtain ⟨x,_,eq⟩ := mem_image.mp h
    exact ⟨x,eq⟩
  let e := Equiv.ofBijective M.run ((Finite.surjective_iff_bijective).mp sur)
  let E := (univ : Finset (V v×V v)).filter (fun z => G.Adj z.1 z.2)
  let f : (V v×V v) → (V v×V v) := Prod.map e e
  have inj : Function.Injective f := e.injective.prodMap e.injective
  have inc : E.image f⊆E := by
    rintro z hz; obtain ⟨⟨x,y⟩,xy,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,M.edges x (mem_univ _) y (mem_univ _) (mem_filter.mp xy).2⟩
  have eq := eq_of_subset_of_card_le inc (card_image_of_injective E inj).ge
  let iso : G ≃g G := {
    toEquiv := e
    map_rel_iff' := by
      intro x y
      constructor
      · intro h
        have hit : f (x,y)∈E := mem_filter.mpr ⟨mem_univ _,h⟩
        rw [←eq] at hit
        obtain ⟨z,hz,zz⟩ := mem_image.mp hit
        have eqz := inj zz
        subst z
        exact (mem_filter.mp hz).2
      · exact M.edges x (mem_univ _) y (mem_univ _) }
  exact ⟨iso,M.root,fun x => M.weights x (mem_univ _)⟩


theorem symmetry (ht : G.IsTree) {s t : Located G} (p0 : s.c=t.c) (p1 : s.p=t.p)
    (aug : augmented G s=augmented G t) : ∃ e : G ≃g G,e s.c=t.c ∧ e s.x=t.x := by
  have second (s : Located G) : port G (insert s.x (tips G)) s.p s.c=port G (tips G) s.p s.c := by
    apply off_site G _
    rw [←side_compl G ht s.edge,mem_compl]
    exact not_not_intro s.within
  let A:=insert s.x (tips G)
  let B:=insert t.x (tips G)
  have r : port G A s.p s.c=port G B t.p t.c := (second s).trans (by rw [p0,p1,second t])
  obtain ⟨L⟩:=match_ports G ht A B (subset_insert ..) (subset_insert ..) s.edge t.edge aug
  obtain ⟨R⟩:=match_ports G ht A B (subset_insert ..) (subset_insert ..) s.edge.symm t.edge.symm r
  obtain ⟨M⟩:=ReducedPaint.join_edge G ht (color A) (color B) s.edge.symm t.edge.symm R L
  obtain ⟨e,ec,co⟩:=rooted_global G (color A) (color B) M
  have h:=co s.x
  have xn : e s.x∉tips G := by
    intro hh
    exact s.interior (mem_filter.mpr ⟨mem_univ _,(e.degree_eq s.x) ▸ (mem_filter.mp hh).2⟩)
  refine ⟨e,ec,?_⟩
  by_contra miss
  simp [color,A,B,miss,xn] at h

open Classical in
theorem weighted_classes (ht : G.IsTree) {I : Type*} [DecidableEq I] (S : Finset I) (w : I → Located G) (a : V v → ℚ)
    (c p : V v) (inv : ∀ (e : G ≃g G),e c=c → ∀ x,a (e x)=a x)
    (same : ∀ i∈S,(w i).c=c ∧ (w i).p=p)
    (h : ∑ i∈S,StoppedDescent.constQ (a (w i).x)*response G (w i)=0) :
    ∀ i∈S,a (w i).x=0 := by
  classical
  let Q:=port G (tips G) c p
  have norm_ (w : Located G) : (response G w).eval 1=0 := by simp [response,base,augmented,port_norm]
  have sameQ (i) (hi : i∈S) : base G (w i)=Q := by simp [base,Q,(same i hi).1,(same i hi).2]
  intro i hi
  obtain ⟨L,hL⟩ := has_trace G ht (w i)
  let T:=S.filter (fun j => traces G ht (w j) L)
  have zero_ : ∑ j∈T,a (w j).x=0 := by
    apply StoppedDescent.paths (base G) (response G) (next G ht) (stopped G) kernel startValue
      (fun s => port_prime G ht Subset.rfl s.edge) (fun _ => port_norm ..) norm_ (degree_bound G ht)
      (atom_response G ht) (at_root G ht) (recursive G ht) (kernel_ne G) S w _ Q sameQ h L
  have const (j) (hj : j∈T) : a (w j).x=a (w i).x := by
    have wj:= (mem_filter.mp hj).1
    have eq:=equal_response G ht ((sameQ j wj).trans (sameQ i hi).symm) (mem_filter.mp hj).2 hL
    unfold response at eq
    rw [sameQ j wj,sameQ i hi] at eq
    obtain ⟨e,ec,ep⟩ := symmetry G ht ((same j wj).1.trans (same i hi).1.symm)
      ((same j wj).2.trans (same i hi).2.symm) (sub_left_inj.mp eq)
    rw [(same j wj).1,(same i hi).1] at ec
    rw [←ep,inv e ec]
  rw [sum_congr rfl const,sum_const,nsmul_eq_mul] at zero_
  exact (mul_eq_zero.mp zero_).resolve_left (by exact_mod_cast (card_pos.mpr (show T.Nonempty from ⟨i,mem_filter.mpr ⟨hi,hL⟩⟩)).ne')

end MarkedSites

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric OrientedTreeSide
namespace MarkedSites
variable {v : ℕ}
noncomputable def forced (G : SimpleGraph (V v)) [DecidableRel G.Adj] (c p x : V v) : Code :=
  ∑ U∈(localSet G (tips G) c p).powerset,term U.card (rootHull G p (insert x U)).card

noncomputable def subsetTerm (G : SimpleGraph (V v)) (p : V v) (U : Finset (V v)) : Code :=
  if U=∅ then 1 else term U.card (rootHull G p U).card

theorem expanded (G : SimpleGraph (V v)) (A : Finset (V v)) (c p : V v) :
    port G A c p=∑ U∈(localSet G A c p).powerset,subsetTerm G p U := by
  classical
  let S:=localSet G A c p
  have h:=sum_erase_add S.powerset (subsetTerm G p) (mem_powerset.mpr (empty_subset S))
  rw [←h]
  change 1+∑ U∈subs S,term U.card (charge em 1 (rootHull G p (U.image (Function.Embedding.refl _))))=_
  rw [add_comm]
  have eq_ (U : Finset (V v)) : U.image (Function.Embedding.refl _)=U := by ext y; simp
  simp only [subsetTerm,if_pos rfl]
  congr 1
  apply sum_congr rfl
  intro U hu
  have ne:=nonempty_iff_ne_empty.mp (mem_subs.mp hu).1
  simp [ne,eq_,charge]

theorem append_site (G : SimpleGraph (V v)) [DecidableRel G.Adj] (s : Located G) :
    augmented G s=base G s+(X-1)*forced G s.c s.p s.x := by
  classical
  let L:=localSet G (tips G) s.c s.p
  have ne : s.x∉L := fun h => s.interior (mem_inter.mp h).1
  have ins : localSet G (insert s.x (tips G)) s.c s.p=insert s.x L := by
    ext y; by_cases h : y=s.x
    · subst y; simp [localSet,s.within]
    · simp [localSet,L,h]
  rw [augmented,base,expanded,expanded,ins,sum_powerset_insert ne]
  apply congrArg (_+·)
  rw [forced,mul_sum]
  apply sum_congr rfl
  intro U hu
  have out : s.x∉U := fun h => ne (mem_powerset.mp hu h)
  simp only [subsetTerm,insert_ne_empty,if_false,card_insert_of_notMem out,term,pow_succ]
  ring

theorem forced_one (G : SimpleGraph (V v)) [DecidableRel G.Adj] (c p x : V v) :
    ((forced G c p x).eval 1).eval 1=1 := by
  classical
  let f (U : Finset (V v)):=term U.card (rootHull G p (insert x U)).card
  unfold forced
  rw [eval_finsetSum,eval_finsetSum,sum_eq_single ∅]
  · simp [term]
  · intro U hu not0
    have hn : U.card≠0 := fun eq => not0 (card_eq_zero.mp eq)
    simp [term,hn]
  · simp
end MarkedSites

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric OrientedTreeSide MarkedSites in
theorem fixed_core_pinned_interior_site_rank {v : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (c p : Fin v) (e : G.Adj c p) (a : Fin v → ℚ) (inv : ∀ (E : G ≃g G),E c=c → ∀ x,a (E x)=a x)
    (zero_ : ∑ x∈side G c p \ tips G,StoppedDescent.constQ (a x)*forced G c p x=0) :
    ∀ x∈side G c p \ tips G,a x=0 := by
  classical
  let S:=side G c p \ tips G
  let w (i : ↥S) : Located G:=⟨c,p,e,i,(mem_sdiff.mp i.property).1,(mem_sdiff.mp i.property).2⟩
  have za : (∑ i : ↥S,StoppedDescent.constQ (a i)*forced G c p i)=0 := by
    rw [Finset.univ_eq_attach,Finset.sum_attach S (fun x => StoppedDescent.constQ (a x)*forced G c p x)]; exact zero_
  have es:=congrArg (fun P : Code => (P.eval 1).eval 1) za
  have zs : ∑ i : ↥S,a i=0 := by
    simpa only [eval_finsetSum,eval_mul,StoppedDescent.constQ,eval_C,forced_one,mul_one,eval_zero] using es
  have cc : ∑ i : ↥S,StoppedDescent.constQ (a i)=0 := by simp only [StoppedDescent.constQ,←map_sum,zs,map_zero]
  have all_ : ∑ i : ↥S,StoppedDescent.constQ (a (w i).x)*response G (w i)=0 := by
    have individual (i : ↥S) : response G (w i)=(X-1)*(forced G c p i-port G (tips G) c p) := by
      rw [response,append_site]
      change _=_; dsimp only [w,base]
      ring
    simp_rw [individual]
    change ∑ i : ↥S,StoppedDescent.constQ (a i)*((X-1)*(forced G c p i-port G (tips G) c p))=0
    simp_rw [mul_left_comm (StoppedDescent.constQ _) (X-1)]
    rw [←mul_sum]
    simp_rw [mul_sub]
    rw [sum_sub_distrib,←sum_mul,za,cc,zero_mul,sub_zero,mul_zero]
  intro x hx
  exact weighted_classes G ht univ w a c p inv (fun _ _ => ⟨rfl,rfl⟩) all_ ⟨x,hx⟩ (mem_univ _)
