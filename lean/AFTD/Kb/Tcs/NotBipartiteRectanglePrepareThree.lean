import AFTD.Prelude
import AFTD.Kb.Tcs.NotBipartiteRectangleThreeStep
import AFTD.Kb.Tcs.BipartitePrepareEightEndpoints
import AFTD.Kb.Tcs.BipartitePrepareEightAt03
import AFTD.Kb.Tcs.BipartitePrepareEightAt04
import AFTD.Kb.Tcs.BipartitePrepareEightAt02
import AFTD.Kb.Tcs.BipartitePrepareEightAt05
import AFTD.Kb.Tcs.BipartitePrepareEightAt10
import AFTD.Kb.Tcs.BipartitePrepareEightAt13
import AFTD.Kb.Tcs.BipartitePrepareEightAt14
import AFTD.Kb.Tcs.BipartitePrepareEightAt16
import AFTD.Kb.Tcs.BipartitePrepareEightAt20
import AFTD.Kb.Tcs.BipartitePrepareEightAt21
import AFTD.Kb.Tcs.BipartitePrepareEightAt26
import AFTD.Kb.Tcs.BipartitePrepareEightAt27
import AFTD.Kb.Tcs.BipartitePrepareEightAt31
import AFTD.Kb.Tcs.BipartitePrepareEightAt32
import AFTD.Kb.Tcs.BipartitePrepareEightAt35
import AFTD.Kb.Tcs.BipartitePrepareEightAt37

/-!
# not_bipartite_rectangle_prepare_three

Topic: graphs   Node: 95700dbca221

Provenance: helper lemma. OP-3897, arXiv:2612.27174 section 6. A repairs-first approach after the diagonal matching theorem. The paper uses a different switching argument.

The following assertion is false. For any positive dimensions and Boolean matrix with half-true rows and columns, take an involution P on true cells pairing opposite corners of alternating rectangles. One matched pair uses the two cross corners. The load of a cell counts such uses, equivalently the number of true cells whose row and partner column yield that cell. Holes are unused false cells. If there is a hole, there are valid involutions R and Q on the same true cells, with R giving every cell the same load as P, Q differing from R on at most six true cells, and Q having strictly fewer holes than P.
-/

namespace EightCycleTrap
open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

theorem check : ∀ a b : T, lab a b ∈ H → ok a b = true →
    ∀ p, p ≠ b → old a p = true →
    ∀ c, c ≠ a → c ≠ b → ok p c = true →
    ∀ q, q ≠ a → q ≠ p → old b q = true →
    ∀ r, old c r = true → ok q r = true →
      (c = q → r = b) → (c ≠ q → r ≠ a ∧ r ≠ b ∧ r ≠ p ∧ r ≠ q) →
      pass a b p c q r = true := by
  intro a b h
  rcases bipartite_prepare_eight_endpoints a b h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · exact bipartite_prepare_eight_at_0_3 a b h0 h
  · exact bipartite_prepare_eight_at_0_4 a b h1 h
  · exact bipartite_prepare_eight_at_0_2 a b h2 h
  · exact bipartite_prepare_eight_at_0_5 a b h3 h
  · exact bipartite_prepare_eight_at_1_0 a b h4 h
  · exact bipartite_prepare_eight_at_1_3 a b h5 h
  · exact bipartite_prepare_eight_at_1_4 a b h6 h
  · exact bipartite_prepare_eight_at_1_6 a b h7 h
  · exact bipartite_prepare_eight_at_2_0 a b h8 h
  · exact bipartite_prepare_eight_at_2_1 a b h9 h
  · exact bipartite_prepare_eight_at_2_6 a b h10 h
  · exact bipartite_prepare_eight_at_2_7 a b h11 h
  · exact bipartite_prepare_eight_at_3_1 a b h12 h
  · exact bipartite_prepare_eight_at_3_2 a b h13 h
  · exact bipartite_prepare_eight_at_3_5 a b h14 h
  · exact bipartite_prepare_eight_at_3_7 a b h15 h

theorem occ_eq (U : Finset T) (R S : T → T) (e : ∀ x ∈ U, R x = S x)
    (z : Cell) : occ U R z = occ U S z := by
  unfold occ
  congr 1
  apply filter_congr
  intro x hx
  simp only [target,e x hx]

theorem bound (Q R : T → T)
    (qr : ∀ t, Q (Q t) = t ∧ A t.val.1 (Q t).val.2 = false)
    (rr : ∀ t, R (R t) = t ∧ A t.val.1 (R t).val.2 = false)
    (loads : ∀ z, occ univ R z = w z)
    (few : (univ.filter fun a : T => R a ≠ Q a).card ≤ 6)
    (less : (miss Q).card < H.card) : False := by
  obtain ⟨z,hz,hn⟩ : ∃ z ∈ H, z ∉ miss Q := by
    by_contra! h
    exact (Nat.not_le.mpr less) (card_le_card h)
  have hz0 := hz
  rw [← orig] at hz0
  have positive : occ univ Q z ≠ 0 := by
    intro h
    exact hn (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz0).2.1,h⟩)
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero positive)
  have hza : lab a (Q a) = z := (mem_filter.mp ha).2
  have iq := fun t => (qr t).1
  have ir := fun t => (rr t).1
  have nr (t : T) : R t ≠ t := by
    intro h
    have e := (rr t).2
    rw [h,t.property] at e
    contradiction
  have nq (t : T) : Q t ≠ t := by
    intro h
    have e := (qr t).2
    rw [h,t.property] at e
    contradiction
  have okq (t : T) : ok t (Q t) = true := by
    have e := (qr (Q t)).2
    rw [iq] at e
    simp [ok, (qr t).2,e]
  have pos (t : T) : 0 < w (lab t (R t)) := by
    rw [← loads]
    exact card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have oldr (t : T) : old t (R t) = true := by
    have e := (rr (R t)).2
    have f := pos (R t)
    rw [ir] at e f
    simp [old,ok,(rr t).2,e,pos t,f]
  have ne : R a ≠ Q a := by
    intro h
    have e := pos a
    rw [h,hza,← weights,(mem_filter.mp hz0).2.2] at e
    omega
  let b := Q a
  let p := R a
  let c := Q p
  let q := R b
  let r := R c
  let U : Finset T := {a,b,p,c,q,r}
  let F := localOld a b p c q r
  let G := ThreeFlipTrap.splice F a b c
  have qa : Q a = b := rfl
  have qb : Q b = a := iq a
  have qp : Q p = c := rfl
  have qc : Q c = p := iq p
  have ra : R a = p := rfl
  have rp : R p = a := ir a
  have rb : R b = q := rfl
  have rq : R q = b := ir b
  have rc : R c = r := rfl
  have rx : R r = c := ir c
  have pb : p ≠ b := ne
  have pa : p ≠ a := nr a
  have ba : b ≠ a := nq a
  have cp : c ≠ p := nq p
  have qnb : q ≠ b := nr b
  have ca : c ≠ a := by grind
  have cb : c ≠ b := by grind
  have qna : q ≠ a := by grind
  have qnp : q ≠ p := by grind
  have iden : Q = ThreeFlipTrap.splice R a b c :=
    ThreeFlipTrap.identify R Q ir nr iq nq few a b c qa qp pb
  have qrOK : ok q r = true := by
    by_cases h : c = q
    · have hr : r = b := by grind
      have e := (rr b).2
      have f := (rr q).2
      rw [rb] at e
      rw [rq] at f
      simp [ok,hr,e,f]
    have eq : Q q = r := by
      have f := congrFun iden q
      simpa only [ThreeFlipTrap.splice,ra,rb,rc,if_neg qna,if_neg qnb,if_neg qnp,
        if_neg (Ne.symm h),if_true] using f
    rw [← eq]
    exact okq q
  have cert := check a b (hza.symm ▸ hz) (okq a) p pb (oldr a) c ca cb (okq p)
    q qna qnp (oldr b) r (oldr c) qrOK (by grind) (by grind)
  have fe : ∀ x ∈ U, F x = R x := by
    intro x hx
    simp only [U,mem_insert,mem_singleton] at hx
    unfold F localOld
    split_ifs <;> grind
  have fa : F a = p := (fe a (by simp [U])).trans ra
  have fb : F b = q := (fe b (by simp [U])).trans rb
  have fc : F c = r := (fe c (by simp [U])).trans rc
  have ge : ∀ x ∈ U, G x = Q x := by
    intro x hx
    have e := congrFun iden x
    unfold G ThreeFlipTrap.splice
    rw [e]
    simp only [ThreeFlipTrap.splice,fa,fb,fc,ra,rb,rc,fe x hx]
  have out (x : T) (hx : x ∉ U) : Q x = R x := by
    simp only [U,mem_insert,mem_singleton] at hx
    have e := congrFun iden x
    simp only [ThreeFlipTrap.splice,ra,rb,rc] at e
    split_ifs at e <;> grind
  have hcert : 4 ≤ (lost U F G).card := by
    unfold pass at cert
    apply of_decide_eq_true cert
    intro x _
    rw [occ_eq U F R fe, ← loads]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have sub : lost U F G ⊆ miss Q := by
    intro t ht
    obtain ⟨_,zz,allR,noQ⟩ := mem_filter.mp ht
    rw [occ_eq U F R fe,← loads] at allR
    rw [occ_eq U G Q ge] at noQ
    have sub' : univ.filter (fun a => target R a = t) ⊆ U := by
      have eq := eq_of_subset_of_card_le
        (show U.filter (fun a => target R a = t) ⊆ univ.filter (fun a => target R a = t)
          from filter_subset_filter _ (subset_univ _)) allR
      rw [← eq]
      exact filter_subset _ _
    refine mem_filter.mpr ⟨mem_univ _,zz,?_⟩
    by_contra h
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    have labx := (mem_filter.mp hx).2
    by_cases hxu : x ∈ U
    · have hp : 0 < occ U Q t := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxu,labx⟩⟩
      omega
    · apply hxu
      apply sub'
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simpa only [target,out x hxu] using labx
  have hle := hcert.trans (card_le_card sub)
  rw [four] at less
  omega

end EightCycleTrap

theorem not_bipartite_rectangle_prepare_three :
    ¬ (∀ (m n : ℕ), 0 < m → 0 < n → ∀ A : Fin m → Fin n → Bool,
    (∀ i, 2 * (Finset.univ.filter (fun j => A i j = true)).card = n) →
    (∀ j, 2 * (Finset.univ.filter (fun i => A i j = true)).card = m) →
    let T := {x : Fin m × Fin n // A x.1 x.2 = true}
    let valid := fun P : T → T =>
      ∀ a, P (P a) = a ∧ A a.val.1 (P a).val.2 = false
    let load := fun (P : T → T) (z : Fin m × Fin n) =>
      (Finset.univ.filter (fun a : T => (a.val.1, (P a).val.2) = z)).card
    let holes := fun P : T → T =>
      (Finset.univ.filter (fun z : Fin m × Fin n => A z.1 z.2 = false ∧ load P z = 0)).card
    ∀ P : T → T, valid P → 0 < holes P →
    ∃ R Q : T → T, valid R ∧ valid Q ∧ (∀ z, load R z = load P z) ∧
      (Finset.univ.filter (fun a : T => R a ≠ Q a)).card ≤ 6 ∧ holes Q < holes P) := by
  intro claim
  have ex := claim 6 8 (by decide) (by decide) EightCycleTrap.A
    (by decide +kernel) (by decide +kernel) EightCycleTrap.P EightCycleTrap.paired
    (show 0 < (EightCycleTrap.miss EightCycleTrap.P).card by
      rw [EightCycleTrap.orig,EightCycleTrap.four]; decide)
  obtain ⟨R,Q,hr,hq,eq,few,less⟩ := ex
  exact EightCycleTrap.bound Q R hq hr (fun z => (eq z).trans (EightCycleTrap.weights z)) few
    (by rw [← EightCycleTrap.orig]; exact less)
