import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneDominatingCoreDensityGapWithoutSevenVertexAttachment
import AFTD.Kb.Tcs.TwoImmuneDominatingNoncubicCoreEdgeCharge
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.TwoImmuneSharpBoundAndExtremalBlocksWithADominatingNoncubicVertex
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# dominated_two_immune_graph_has_positive_integer_owner_prices_with_exact_sum

Topic: graphs   Node: e39f8898fd7d

Provenance: helper lemma. Original proof toward Question 1 of arXiv:2611.26556 (OP-2092).

For a noncubic set dominating the noncubic exterior vertices in a 2-immune graph of order at least five, delete the regular and needy exterior vertices from the indexing set. Each remaining vertex has strictly positive doubled price. The sum of these prices, plus six times the core-to-cubic incidences, fourteen times the internal core edges and thirty times the number of exterior noncubic vertices, equals twelve times the number of cubic vertices plus fourteen times the edges among noncubic vertices and six times the cubic vertices seen by the core.
-/

open Finset
open scoped Classical
noncomputable section
namespace Domination2092
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem owner_map (G : SimpleGraph V) (imm : graph_is_d_immune G 2)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (none : ¬blade G S) :
    let X := out G S
    let A := X.filter (regular G S)
    let B := X.filter (fun i => ¬regular G S i ∧ ¬needs G S i)
    let I := cubes G \ seen G S
    ∃ f : V → V, (∀ i∈A,f i∈B ∧ near G i I⊆near G (f i) I) ∧
      ∀ w∈B,(A.filter (fun i => f i=w)).card≤eligible (near G w (cubes G)).card (near G w (seen G S)).card := by
  classical
  let X := out G S
  let A := X.filter (regular G S)
  let B := X \ A
  let I := cubes G \ seen G S
  let E := B.filter (fun w => 4 ≤ (near G w I).card)
  have ax : A⊆X := Finset.filter_subset _ _
  have reg {i : V} (h : i∈A) := (Finset.mem_filter.mp h).2
  have seenSub : seen G S⊆cubes G := by
    intro u hu; obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu; exact (mem_near.mp hi).2
  have split (i : V) : (near G i I).card+(near G i (seen G S)).card=(near G i (cubes G)).card := by
    have eq := inc_right G ({i} : Finset V) seenSub
    simpa only [inc,Finset.sum_singleton] using eq
  have get (i : V) (hi : i∈A) : ∃ w∈E, near G i I⊆near G w I := by
    rcases regular_alternative G imm S sub (ax hi) (reg hi) with ⟨w,wx,bad,sw⟩|⟨C,p,ps,_,cx,cs,rows,leaf⟩
    · have cover : near G i I⊆near G w I := by
        intro u hu; obtain ⟨ai,ui⟩ := mem_near.mp hu
        have c := sw (mem_near.mpr ⟨ai,(Finset.mem_sdiff.mp ui).1⟩)
        exact mem_near.mpr ⟨(mem_near.mp c).1,ui⟩
      have s := split i; have four := (reg hi).2.2.1; have zero := (reg hi).2.2.2
      have large := Finset.card_le_card cover
      exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨wx,fun wa => bad (reg wa)⟩,by omega⟩,cover⟩
    · exact False.elim (none ⟨C,near G i (cubes G),p,ps,cx,Finset.inter_subset_right,
          cs,(reg hi).2.2.1,rows,leaf⟩)
  let owner (i : V) := if hi : i∈A then (get i hi).choose else i
  have assigned {i : V} (hi : i∈A) : owner i∈E ∧ near G i I⊆near G (owner i) I := by
    simpa only [owner,dif_pos hi] using (get i hi).choose_spec
  let D (w : V) := A.filter (fun i => owner i=w)
  have cover (w : V) (wb : w∈B) : (D w).card ≤ eligible (near G w (cubes G)).card (near G w (seen G S)).card := by
    have noA := (Finset.mem_sdiff.mp wb).2
    have noD : w∉D w := fun h => noA (Finset.mem_filter.mp h).1
    by_cases small : 4≤(near G w I).card
    · have cnt (u : V) (uw : u∈near G w I) : (near G u (D w)).card≤2 := by
        have wu := (mem_near.mp uw).1.symm
        have incl : insert w (near G u (D w)) ⊆ G.neighborFinset u := Finset.insert_subset
          ((G.mem_neighborFinset _ _).mpr wu) Finset.inter_subset_left
        have bound := Finset.card_le_card incl
        rw [Finset.card_insert_of_notMem (fun h => noD (mem_near.mp h).2),G.card_neighborFinset_eq_degree,
          mem_cubes.mp (Finset.mem_sdiff.mp (mem_near.mp uw).2).1] at bound
        omega
      have sum := Finset.sum_le_sum (s := near G w I) cnt
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at sum
      change inc G (near G w I) (D w)≤(near G w I).card*2 at sum
      rw [flip] at sum
      have eq : inc G (D w) (near G w I)=(D w).card*4 := by
        unfold inc
        rw [Finset.sum_congr rfl (g := fun _ => 4)]; swap
        · intro i hi
          obtain ⟨ia,ow⟩ := Finset.mem_filter.mp hi
          have part := (assigned ia).2
          have whole : near G i (near G w I)=near G i I := by
            ext u; simp only [mem_near]
            constructor
            · exact fun h => ⟨h.1,h.2.2⟩
            · intro h
              have m := mem_near.mp (part (mem_near.mpr h)); rw [ow] at m
              exact ⟨h.1,m⟩
          rw [whole]
          have q := split i; have l := (reg ia).2.2.1; have z := (reg ia).2.2.2; omega
        · simp
      have sp := split w
      unfold eligible; rw [if_pos (by omega)]; omega
    · have emp : D w=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro i hi
        obtain ⟨ia,ow⟩ := Finset.mem_filter.mp hi
        have h := (Finset.mem_filter.mp (assigned ia).1).2
        exact small (ow ▸ h)
      rw [emp,Finset.card_empty]; omega
  refine ⟨owner,?_,?_⟩
  · intro i hi
    obtain ⟨ow,sh⟩ := assigned hi
    obtain ⟨wb,lg⟩ := Finset.mem_filter.mp ow
    obtain ⟨wx,wa⟩ := Finset.mem_sdiff.mp wb
    have rr : ¬regular G S (owner i) := fun h => wa (Finset.mem_filter.mpr ⟨wx,h⟩)
    have nn : ¬needs G S (owner i) := by
      intro n
      have lo := Finset.card_le_card (show near G (owner i) I⊆near G (owner i) (cubes G) from Finset.inter_subset_inter_left Finset.sdiff_subset)
      have two := n.2.2.1; omega
    exact ⟨Finset.mem_filter.mpr ⟨wx,rr,nn⟩,sh⟩
  · intro w hw
    obtain ⟨wx,rr,_⟩ := Finset.mem_filter.mp hw
    exact cover w (Finset.mem_sdiff.mpr ⟨wx,fun h => rr (Finset.mem_filter.mp h).2⟩)

def priceRow (G : SimpleGraph V) (S : Finset V) (v : V) :=
  2*(allot G S v-15)+(near G v (out G S)).card-(near G v ((out G S).filter (needs G S))).card
def owners (G : SimpleGraph V) (S : Finset V) := (out G S).filter (fun i => ¬regular G S i ∧ ¬needs G S i)

theorem profile_budget (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (dom : ∀v∈out G S,(near G v S).Nonempty) :
    (∀ v∈owners G S,0<priceRow G S v) ∧
    (∑ v∈owners G S,priceRow G S v)+6*inc G S (cubes G)+14*inner G S+30*(out G S).card =
      12*(cubes G).card+14*inner G (cubes G)ᶜ+6*(seen G S).card := by
  classical
  let X := out G S
  let W := X.filter (needs G S)
  let Z := seen G S
  let P := cubes G
  have aa (i : V) : (near G i W).card ≤ (near G i X).card :=
    Finset.card_le_card (Finset.inter_subset_inter_left (Finset.filter_subset _ _))
  have exactRow (i : V) (ix : i∈X) :
      priceRow G S i+(near G i W).card+30=2*allot G S i+(near G i X).card := by
    have ub := aa i
    have lb := needy_neighbors_charge G imm hn S sub ix (dom i ix)
    change 15+(near G i W).card≤allot G S i at lb
    change (2*(allot G S i-15)+(near G i X).card-(near G i W).card)+_+_=_; omega
  constructor
  · intro v h
    obtain ⟨vx,ir,no⟩ := Finset.mem_filter.mp h
    have lb := needy_neighbors_charge G imm hn S sub vx (dom v vx)
    change 15+(near G v W).card≤allot G S v at lb
    have eq := exactRow v vx
    by_contra! off
    have zero : (near G v X).card=0 := by omega
    have count : allot G S v=15 := by omega
    have j := Finset.card_pos.mpr (dom v vx)
    have d := degree_split G S sub v
    have dg := two_immune_min_degree_ge_three G imm (by omega) v
    have not3 := (mem_out.mp vx).1; simp only [mem_cubes] at not3
    change (near G v S).card+(near G v X).card+(near G v (cubes G)).card=G.degree v at d
    unfold allot at count; rw [if_neg no] at count
    change 7*(near G v S).card+3*(near G v X).card+2*(near G v (cubes G)).card+(near G v (seen G S)).card+0=15 at count
    have single : (near G v S).card=1 := by omega
    have tl : (near G v (cubes G)).card ≠ 3 := by
      intro three
      have ml := Finset.card_le_card (unique_three G imm hn S sub single zero three)
      omega
    apply ir
    exact ⟨single,zero,by omega,by omega⟩
  · have sm := Finset.sum_congr rfl (s₁ := X) (fun i ix => exactRow i ix)
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,← Finset.mul_sum] at sm
    change (∑i∈X,priceRow G S i)+inc G X W+X.card*30 = 2*(∑i∈X,allot G S i)+inc G X X at sm
    rw [twice_inner] at sm
    have wd : inc G X W=W.card := by
      rw [flip]; unfold inc; rw [Finset.sum_congr rfl (g:=fun _ => 1) (fun i hi => (Finset.mem_filter.mp hi).2.2.1)]; simp
    have diff (i : V) (ix : i∈X) (notOwner : i∉owners G S) :
        priceRow G S i=(if needs G S i then 1 else 0) := by
      have ex := exactRow i ix
      by_cases nd : needs G S i
      · have none : near G i W=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
          intro w hw; obtain ⟨ew,ww⟩ := mem_near.mp hw
          obtain ⟨wx,nw⟩ := Finset.mem_filter.mp ww
          exact not_adj_needs G imm hn S sub ix wx nd nw ew)
        have one := nd.2.1
        have val : allot G S i=15 := by
          obtain ⟨j,k,l,b⟩ := nd; simp [allot,needs,j,k,l,b]
        change (near G i X).card=1 at one
        rw [none,Finset.card_empty,val,one] at ex
        rw [if_pos nd]; omega
      · have rg : regular G S i := by
          by_contra n; exact notOwner (Finset.mem_filter.mpr ⟨ix,n,nd⟩)
        have zero := rg.2.1; change (near G i X).card=0 at zero
        have ub := aa i
        have val : allot G S i=15 := by
          obtain ⟨j,k,l,b⟩ := rg; simp [allot,nd,j,k,l,b]
        rw [if_neg nd]; omega
    have ox : owners G S⊆X := Finset.filter_subset _ _
    have div := Finset.sum_sdiff ox (f := priceRow G S)
    have changeSum : (∑ i∈X \ owners G S,priceRow G S i)=W.card := by
      rw [Finset.sum_congr rfl (g:=fun i => if needs G S i then 1 else 0)
        (fun i hi => diff i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)]
      have eq : (X \ owners G S).filter (needs G S)=W := by
        ext i; simp only [Finset.mem_filter,Finset.mem_sdiff,owners,W]; tauto
      rw [← Finset.sum_filter,eq]; simp
    rw [changeSum] at div
    have book := allot_exact G imm S sub
    change (∑ v∈X,allot G S v)+3*inc G S P+7*inner G S+inner G X =
      6*P.card+7*inner G Pᶜ+3*Z.card+W.card at book
    change _+6*inc G S P+14*inner G S+30*X.card=12*P.card+14*inner G Pᶜ+6*Z.card
    omega

end Domination2092
end

open scoped Classical in
open Domination2092 in
theorem dominated_two_immune_graph_has_positive_integer_owner_prices_with_exact_sum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (dom : ∀v∈out G S,(near G v S).Nonempty) :
    (∀ v∈owners G S,0<priceRow G S v) ∧
    (∑ v∈owners G S,priceRow G S v)+6*inc G S (cubes G)+14*Domination2092.inner G S+30*(out G S).card =
      12*(cubes G).card+14*Domination2092.inner G (cubes G)ᶜ+6*(seen G S).card := by
  exact Domination2092.profile_budget G imm hn S sub dom
