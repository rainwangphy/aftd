import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarRamseyRecurrence
import AFTD.Kb.Tcs.EvenLinkedDoubleStarSmallerArmSubgraph
import AFTD.Kb.Tcs.SimpleGraphRamseyNumber
import AFTD.Kb.Tcs.SimpleGraphRamseyProperty
import AFTD.Kb.Tcs.SimpleGraphRamseyPropertyMono
import AFTD.Kb.Tcs.C

/-!
# even_linked_double_star_global_eight_sevenths

Topic: combinatorics   Node: 96785262a14f

Provenance: original. Related work: Structural reductions for OP-1853 from https://arxiv.org/abs/2611.19632, particularly its polarized pair and shorter-tree construction. The diagonal even-cycle input, where assumed, is the upper bound in https://doi.org/10.1016/0012-365X(74)90151-4. The earlier linked-star upper and two-leaf results are Theorems 1.5 and 1.6 of https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p385.pdf.

Let T(p,n,m) be the even-linked double star with a spine of 2p vertices, n additional leaves at one end and m at the other. Write R(p,n,m) for its two-color diagonal Ramsey number and let F(p,n,m)=max(2n+2p−1,n+2m+3p−1). Assume the diagonal Ramsey number of C₂ₖ is at most 3k−1 for every k≥3. Assume R(q,a,b)=F(q,a,b) for every q≥2 and a≥b≥2 satisfying q≤b+2. Assume R(q,a,2)≤a+3q+3 for every q≥2 and 2≤a<q. Assume also R(q,a,b)≤2(a+b+q−1) for every q≥2, a≥b≥2 with a≥2q. Then 7R(p,n,m)≤8F(p,n,m)+2 for every p≥2 and n≥m≥2.
-/

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private noncomputable def ds1321_uniform_ramsey_bound_R (p n m : ℕ) := simple_graph_ramsey_number
  (even_linked_double_star p n m) (even_linked_double_star p n m)

private theorem ds1321_uniform_ramsey_bound_clique_copy {V U : Type*} [Fintype U] (F : SimpleGraph U)
    (G : SimpleGraph V) (K : Finset V) (size : Fintype.card U ≤ K.card) (cl : G.IsClique (K : Set V)) :
    F.IsContained G := by
  classical
  obtain ⟨f⟩ : Nonempty (U ↪ ↥K) := Function.Embedding.nonempty_of_card_le (by simpa using size)
  let e := f.trans (Function.Embedding.subtype _)
  refine ⟨⟨⟨e,?_⟩,e.injective⟩⟩
  intro i j h; exact cl (f i).property (f j).property (fun he => h.ne (e.injective he))

private def ds1321_uniform_ramsey_bound_clique_in {V : Type*} (G : SimpleGraph V) (a : ℕ) (S : Finset V) : Prop :=
  ∃ K ⊆ S, a ≤ K.card ∧ G.IsClique (K : Set V)

private theorem ds1321_uniform_ramsey_bound_clique_enlarge {V : Type*} [DecidableEq V] (G : SimpleGraph V) (a : ℕ)
    {R S : Finset V} (x : V) (xs : x∈S) (sub : R⊆S.erase x) (ed : ∀ v∈R, G.Adj x v) :
    ds1321_uniform_ramsey_bound_clique_in G a R → ds1321_uniform_ramsey_bound_clique_in G (a+1) S := by
  rintro ⟨K,hK,hc,cl⟩
  have xK : x∉K := fun h => (Finset.mem_erase.mp (sub (hK h))).1 rfl
  refine ⟨insert x K,Finset.insert_subset xs (hK.trans (sub.trans (Finset.erase_subset ..))),?_,?_⟩
  · rw [Finset.card_insert_of_notMem xK]; omega
  · rw [Finset.coe_insert]; exact cl.insert fun v hv _ => ed v (hK hv)

private theorem ds1321_uniform_ramsey_bound_finite_ramsey {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (a b : ℕ) : ∀ S : Finset V, 2^(a+b) ≤ S.card →
    ds1321_uniform_ramsey_bound_clique_in G a S ∨ ds1321_uniform_ramsey_bound_clique_in Gᶜ b S := by
  classical
  have mono (K : SimpleGraph V) (j : ℕ) {R S : Finset V} (sub : R⊆S) :
      ds1321_uniform_ramsey_bound_clique_in K j R → ds1321_uniform_ramsey_bound_clique_in K j S := fun ⟨X,hX,sz,cl⟩ => ⟨X,hX.trans sub,sz,cl⟩
  induction a generalizing b with
  | zero => exact fun S _ => Or.inl ⟨∅,Finset.empty_subset _,by simp,by simp⟩
  | succ a ia =>
    induction b with
    | zero => exact fun S _ => Or.inr ⟨∅,Finset.empty_subset _,by simp,by simp⟩
    | succ b ib =>
      intro S hS
      let c := 2^(a+b+1)
      have size : 2*c ≤ S.card := by
        dsimp [c]; have eq : a+1+(b+1)=(a+b+1)+1 := by omega
        rw [eq,pow_succ,Nat.mul_comm] at hS; exact hS
      have pos : 0 < c := by dsimp [c]; positivity
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      let D := S.erase x
      let R := D.filter (G.Adj x)
      let B := D.filter (fun v => ¬G.Adj x v)
      have parts : R.card+B.card=S.card-1 := by
        rw [show R.card+B.card=D.card from Finset.card_filter_add_card_filter_not (s:=D) (p:=G.Adj x),Finset.card_erase_of_mem hx]
      by_cases red : c ≤ R.card
      · rcases ia (b+1) R (by simpa [c,Nat.add_assoc] using red) with h|h
        · exact Or.inl (ds1321_uniform_ramsey_bound_clique_enlarge G a x hx (Finset.filter_subset ..)
            (fun _ hv => (Finset.mem_filter.mp hv).2) h)
        · exact Or.inr (mono _ _ ((Finset.filter_subset ..).trans (Finset.erase_subset ..)) h)
      · have blue : 2^(a+1+b) ≤ B.card := by
          rw [show a+1+b=a+b+1 by omega]; change c ≤ B.card; omega
        rcases ib B blue with h|h
        · exact Or.inl (mono _ _ ((Finset.filter_subset ..).trans (Finset.erase_subset ..)) h)
        · exact Or.inr (ds1321_uniform_ramsey_bound_clique_enlarge Gᶜ b x hx (Finset.filter_subset ..) (by
            intro v hv; obtain ⟨vd,neg⟩ := Finset.mem_filter.mp hv
            exact ⟨(Finset.mem_erase.mp vd).1.symm,neg⟩) h)

private theorem ds1321_uniform_ramsey_bound_at_ramsey {U : Type*} [Fintype U] (F : SimpleGraph U) :
    simple_graph_ramsey_property F F (simple_graph_ramsey_number F F) := by
  let a := Fintype.card U
  let N := 2^(a+a)
  have existsN : {N : ℕ | 0 < N ∧ simple_graph_ramsey_property F F N}.Nonempty := by
    refine ⟨N,by dsimp [N]; positivity,?_⟩
    intro G
    rcases ds1321_uniform_ramsey_bound_finite_ramsey G a a Finset.univ (by simp [N]) with ⟨K,_,sz,cl⟩|⟨K,_,sz,cl⟩
    · exact Or.inl (ds1321_uniform_ramsey_bound_clique_copy F G K sz cl)
    · exact Or.inr (ds1321_uniform_ramsey_bound_clique_copy F Gᶜ K sz cl)
  exact (Nat.sInf_mem existsN).2

private theorem ds1321_uniform_ramsey_bound_R_mono (p n m M : ℕ) (hm : m ≤ M) : ds1321_uniform_ramsey_bound_R p n m ≤ ds1321_uniform_ramsey_bound_R p n M := by
  let U := even_linked_double_star p n M
  let K := simple_graph_ramsey_number U U
  have pos : 0 < K := by
    let D := {r : ℕ | 0 < r ∧ simple_graph_ramsey_property U U r}
    have nonempty : D.Nonempty := by
      refine ⟨max 1 K,by omega,?_⟩
      exact simple_graph_ramsey_property_mono U U (le_max_right ..) (ds1321_uniform_ramsey_bound_at_ramsey U)
    exact (Nat.sInf_mem nonempty).1
  apply Nat.sInf_le
  refine ⟨pos,?_⟩
  intro G; have sub := even_linked_double_star_smaller_arm_subgraph p n m M hm
  exact (ds1321_uniform_ramsey_bound_at_ramsey U G).imp sub.trans sub.trans

private theorem ds1321_uniform_ramsey_bound_numeric_stop (p n m : ℕ) (hp : m+3 ≤ p) (hm : 2 ≤ m) (hmn : m ≤ n) :
    let j := min (p-m-2) ((3*p-n-2)/5)
    let M := max m (p-j-2)
    let N := max (max (2*n+2*p-1) (n+2*m+3*p-1)) ((8*n+16*p-7)/5)
    j ≤ p-m-2 ∧ M ≤ n+2*j ∧ 2*(n+2*j)+2*(p-j)-1 ≤ N ∧ n+2*j+2*M+3*(p-j)-1 ≤ N := by
  dsimp only
  constructor
  · exact min_le_left .. 
  by_cases clipped : p-m-2 ≤ (3*p-n-2)/5
  · rw [min_eq_left clipped]
    have eq : p-(p-m-2)-2=m := by omega
    rw [eq,max_self]
    exact ⟨by omega,by omega,by omega⟩
  · rw [min_eq_right (by omega : (3*p-n-2)/5 ≤ p-m-2)]
    have a : m ≤ p-(3*p-n-2)/5-2 := by omega
    rw [max_eq_right a]
    exact ⟨by omega,by omega,by omega⟩

private theorem ds1321_uniform_ramsey_bound_transfer_steps (p n m j N : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (hj : j ≤ p-m-2)
    (hp : m+3 ≤ p) (arms : 3 ≤ m ∨ p-1 ≤ n) (room : n+2*m+3*p-1 ≤ N)
    (cycles : ∀ k : ℕ, 3 ≤ k →
      simple_graph_ramsey_number (cycleGraph (2*k)) (cycleGraph (2*k)) ≤ 3*k-1)
    (terminal : ds1321_uniform_ramsey_bound_R (p-j) (n+2*j) m ≤ N) : ds1321_uniform_ramsey_bound_R p n m ≤ N := by
  have recur (i : ℕ) (hi : i < j) : ds1321_uniform_ramsey_bound_R (p-(i+1)) (n+2*(i+1)) m ≤ N → ds1321_uniform_ramsey_bound_R (p-i) (n+2*i) m ≤ N := by
    intro h
    have boundStep := even_linked_double_star_ramsey_recurrence (p-i) (n+2*i) m (by omega) (by omega) (by omega) (by omega) (by omega)
    have eq : p-i-1=p-(i+1) := by omega
    have eqn : n+2*i+2=n+2*(i+1) := by omega
    change ds1321_uniform_ramsey_bound_R (p-i) (n+2*i) m ≤ max (ds1321_uniform_ramsey_bound_R (p-i-1) (n+2*i+2) m)
      (n+2*i+2*m+3+simple_graph_ramsey_number (cycleGraph (2*(p-i-1))) (cycleGraph (2*(p-i-1)))) at boundStep
    have cyc := cycles (p-i-1) (by omega)
    rw [eq,eqn] at boundStep
    apply boundStep.trans; apply max_le h
    rw [←eq]; omega
  have backward (i : ℕ) (le : i ≤ j) : ds1321_uniform_ramsey_bound_R (p-(j-i)) (n+2*(j-i)) m ≤ N := by
    induction i with
    | zero => simpa using terminal
    | succ i ih =>
      have eq : j-i=(j-(i+1))+1 := by omega
      exact recur (j-(i+1)) (by omega) (eq ▸ ih (by omega))
  simpa using backward j (le_refl j)

private theorem ds1321_even_linked_double_star_global_eight_sevenths_aux_uniform_ramsey_bound (p n m : ℕ) (hp : 2 ≤ p) (hm : 2 ≤ m) (hmn : m ≤ n)
    (cycles : ∀ k : ℕ, 3 ≤ k →
      simple_graph_ramsey_number (cycleGraph (2*k)) (cycleGraph (2*k)) ≤ 3*k-1)
    (base : ∀ q a b : ℕ, 2 ≤ q → 2 ≤ b → b ≤ a → q-2 ≤ b →
      simple_graph_ramsey_number (even_linked_double_star q a b) (even_linked_double_star q a b) =
        max (2*a+2*q-1) (a+2*b+3*q-1))
    (two : ∀ q a : ℕ, 2 ≤ q → 2 ≤ a → a < q →
      simple_graph_ramsey_number (even_linked_double_star q a 2) (even_linked_double_star q a 2) ≤ a+3*q+3) :
    let R := simple_graph_ramsey_number (even_linked_double_star p n m) (even_linked_double_star p n m)
    let F := max (2*n+2*p-1) (n+2*m+3*p-1)
    R ≤ max F ((8*n+16*p-7)/5) ∧ 5*R ≤ 6*F := by
  let F := max (2*n+2*p-1) (n+2*m+3*p-1)
  let N := max F ((8*n+16*p-7)/5)
  change ds1321_uniform_ramsey_bound_R p n m ≤ N ∧ 5*ds1321_uniform_ramsey_bound_R p n m ≤ 6*F
  suffices bound : ds1321_uniform_ramsey_bound_R p n m ≤ N by
    exact ⟨bound,by dsimp only [N,F] at *; omega⟩
  by_cases short : p ≤ m+2
  · exact (base p n m hp hm hmn (by omega)).le.trans (le_max_left ..)
  by_cases ex : m=2 ∧ n<p
  · obtain ⟨rfl,hn⟩ := ex
    have h := two p n hp hmn hn
    apply h.trans; dsimp [N,F]; omega
  let j := min (p-m-2) ((3*p-n-2)/5)
  let M := max m (p-j-2)
  obtain ⟨jj,grow,out₁,out₂⟩ := ds1321_uniform_ramsey_bound_numeric_stop p n m (by omega) hm hmn
  change j ≤ p-m-2 at jj
  change M ≤ n+2*j at grow
  change 2*(n+2*j)+2*(p-j)-1 ≤ N at out₁
  change n+2*j+2*M+3*(p-j)-1 ≤ N at out₂
  have terminal : ds1321_uniform_ramsey_bound_R (p-j) (n+2*j) m ≤ N := by
    apply (ds1321_uniform_ramsey_bound_R_mono (p-j) (n+2*j) m M (le_max_left ..)).trans
    dsimp only [ds1321_uniform_ramsey_bound_R]
    rw [base _ _ _ (by omega) (hm.trans (le_max_left ..)) grow (le_max_right ..)]
    exact max_le out₁ out₂
  exact ds1321_uniform_ramsey_bound_transfer_steps p n m j N hm hmn jj (by omega) (by omega) (by dsimp [N,F]; omega) cycles terminal

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private noncomputable def ds1321_global_eight_sevenths_R (p n m : ℕ) := simple_graph_ramsey_number
  (even_linked_double_star p n m) (even_linked_double_star p n m)

private theorem ds1321_global_eight_sevenths_transfer_steps (p n m j N : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (hj : j ≤ p-m-2)
    (hp : m+3 ≤ p) (arms : 3 ≤ m ∨ p-1 ≤ n) (room : n+2*m+3*p-1 ≤ N)
    (cycles : ∀ k : ℕ, 3 ≤ k →
      simple_graph_ramsey_number (cycleGraph (2*k)) (cycleGraph (2*k)) ≤ 3*k-1)
    (terminal : ds1321_global_eight_sevenths_R (p-j) (n+2*j) m ≤ N) : ds1321_global_eight_sevenths_R p n m ≤ N := by
  have recur (i : ℕ) (hi : i < j) : ds1321_global_eight_sevenths_R (p-(i+1)) (n+2*(i+1)) m ≤ N → ds1321_global_eight_sevenths_R (p-i) (n+2*i) m ≤ N := by
    intro h
    have boundStep := even_linked_double_star_ramsey_recurrence (p-i) (n+2*i) m (by omega) (by omega) (by omega) (by omega) (by omega)
    have eq : p-i-1=p-(i+1) := by omega
    have eqn : n+2*i+2=n+2*(i+1) := by omega
    change ds1321_global_eight_sevenths_R (p-i) (n+2*i) m ≤ max (ds1321_global_eight_sevenths_R (p-i-1) (n+2*i+2) m)
      (n+2*i+2*m+3+simple_graph_ramsey_number (cycleGraph (2*(p-i-1))) (cycleGraph (2*(p-i-1)))) at boundStep
    have cyc := cycles (p-i-1) (by omega)
    rw [eq,eqn] at boundStep
    apply boundStep.trans; apply max_le h
    rw [←eq]; omega
  have backward (i : ℕ) (le : i ≤ j) : ds1321_global_eight_sevenths_R (p-(j-i)) (n+2*(j-i)) m ≤ N := by
    induction i with
    | zero => simpa using terminal
    | succ i ih =>
      have eq : j-i=(j-(i+1))+1 := by omega
      exact recur (j-(i+1)) (by omega) (eq ▸ ih (by omega))
  simpa using backward j (le_refl j)

theorem even_linked_double_star_global_eight_sevenths (p n m : ℕ) (hp : 2 ≤ p) (hm : 2 ≤ m) (hmn : m ≤ n)
    (cycles : ∀ k : ℕ, 3 ≤ k →
      simple_graph_ramsey_number (cycleGraph (2*k)) (cycleGraph (2*k)) ≤ 3*k-1)
    (base : ∀ q a b : ℕ, 2 ≤ q → 2 ≤ b → b ≤ a → q-2 ≤ b →
      simple_graph_ramsey_number (even_linked_double_star q a b) (even_linked_double_star q a b) =
        max (2*a+2*q-1) (a+2*b+3*q-1))
    (two : ∀ q a : ℕ, 2 ≤ q → 2 ≤ a → a < q →
      simple_graph_ramsey_number (even_linked_double_star q a 2) (even_linked_double_star q a 2) ≤ a+3*q+3)
    (large : ∀ q a b : ℕ, 2 ≤ q → 2 ≤ b → b ≤ a → 2*q ≤ a →
      simple_graph_ramsey_number (even_linked_double_star q a b) (even_linked_double_star q a b) ≤ 2*(a+b+q-1)) :
    7*simple_graph_ramsey_number (even_linked_double_star p n m) (even_linked_double_star p n m) ≤
      8*max (2*n+2*p-1) (n+2*m+3*p-1)+2 := by
  let F := max (2*n+2*p-1) (n+2*m+3*p-1)
  let N := (8*F+2)/7
  suffices upper : ds1321_global_eight_sevenths_R p n m ≤ N by
    change 7*ds1321_global_eight_sevenths_R p n m ≤ 8*F+2
    dsimp only [N] at upper; omega
  by_cases short : p ≤ m+2
  · have old := base p n m hp hm hmn (by omega)
    apply old.le.trans; dsimp [N,F]; omega
  by_cases ex : m=2 ∧ n<p
  · obtain ⟨rfl,hn⟩ := ex
    apply (two p n hp hmn hn).trans; dsimp [N,F]; omega
  have aff := (ds1321_even_linked_double_star_global_eight_sevenths_aux_uniform_ramsey_bound p n m hp hm hmn cycles base two).1
  by_cases easy : max F ((8*n+16*p-7)/5) ≤ N
  · exact aff.trans easy
  let j := (2*p+3-n)/4
  have jj : j ≤ p-m-2 := by dsimp only [j,N,F] at *; omega
  have terminal := large (p-j) (n+2*j) m (by omega) hm (by omega) (by dsimp only [j]; omega)
  apply ds1321_global_eight_sevenths_transfer_steps p n m j N hm hmn jj (by omega) (by omega) (by dsimp [N,F]; omega) cycles
  apply terminal.trans; dsimp only [j,N,F] at *; omega
