import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxVacancy
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxIntegerIndependentPerturbation

/-!
# efx_three_helpers_two_vacancy_obstruction

Topic: fair_division   Node: aa3ea4a27109

Provenance: original. Related work: Related work: OP-7, IN-3863. The two-helper guarantee efx_two_helpers_vacancy_cover attains the most valuable vacancy. An earlier loss efx_priority_vacancy_loss uses seven agents. Compare arXiv:2612.45371 §3 and Appendix E.1.3, which rules out (E.11) under the four-agent contradiction hypotheses. We test the unconditional extension to three helpers and a prescribed maximal vacancy.

Let A = {7,8,9,10} and S = {4,5,6}, numbering from zero. There exist strictly positive additive item values u for four agents (Fin 4) on eleven goods (Fin 11) with all of the following properties. In each row i the only integer vector z with sum over g of z(g) times u(i,g) equal to zero is the zero vector. Some complete EFX allocation exists. A vacancy means the bundle in slot 3 of some complete allocation in which each agent other than 3 is EFX-seated, comparing against every one-good deletion of every other slot, including slot 3. A is a vacancy. Every vacancy containing A equals A. Agent 3 values every vacancy different from A strictly below A, and values A strictly below S. For every allocation with bundle A in slot 3 and all other agents EFX-seated there is a slot j different from 3 containing good 3 whose removal leaves exactly S. For every two vacancies B and C, A union S is not a subset of B union C.
-/

namespace FreeThree
open Finset
abbrev I := Fin 4
abbrev G := Fin 11
abbrev Bag := Finset G
abbrev Table := I → Bag
abbrev Plan := G → I

def A : Bag := {7,8,9,10}
def H : Bag := {3,4,5,6}
def R : Bag := {4,5,6,7,8,9}
def w : I → G → ℕ :=
  ![![74,74,1,3,1,67,67,54,47,45,1],
    ![1,128,140,5,17,114,1,71,19,1,1],
    ![90,1,105,5,12,1,81,51,22,12,1],
    ![1,1,1,1,101,201,201,210,110,110,10]]
def val (i : I) (B : Bag) : ℕ := ∑ g ∈ B, w i g

def legal (Y : Table) : Prop := ∀ i, i ≠ 3 → ∀ j, i ≠ j →
  ∀ g ∈ Y j, val i ((Y j).erase g) ≤ val i (Y i)
def outcome (Y : Table) : Prop := Y 3 = A ∧ (Y 1 = H ∨ Y 2 = H)

def put (Y : Table) (i : I) (g : G) : Table :=
  fun j => if i = j then insert g (Y j) else Y j
def cut (Y : Table) (U : Bag) : Table := fun i => Y i \ U
def start (B : Bag) : Table := fun i => if i = 3 then B else ∅

lemma upper (Y : Table) (U : Bag) (i : I) :
    val i (Y i) ≤ val i (cut Y U i) + val i U := by
  have sub : Y i ⊆ cut Y U i ∪ U := by
    intro g h
    by_cases h' : g ∈ U
    · exact mem_union_right _ h'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,h'⟩)
  unfold val
  rw [← sum_union (show Disjoint (cut Y U i) U from sdiff_disjoint)]
  exact sum_le_sum_of_subset sub

lemma extend (σ : Plan) (U : Bag) (g : G) :
    put (cut (bundle_of σ) U) (σ g) g = cut (bundle_of σ) (U.erase g) := by
  funext j
  ext x
  by_cases hj : σ g = j <;> by_cases e : x = g <;>
    simp [put,cut,bundle_of,e,hj]

def ix (k : ℕ) : I := ⟨k % 4, Nat.mod_lt _ (by decide)⟩
def item (k : ℕ) : G := ⟨k % 11, Nat.mod_lt _ (by decide)⟩

-- A 16-bit tag either checks a terminal seating, exhibits a helper's
-- violated comparison even with all of U, or branches on one good.
def stop (t : ℕ) (U : Bag) (Y : Table) : Bool :=
  if t = 0 then decide (U = ∅ ∧ Y 3 = A ∧ (Y 1 = H ∨ Y 2 = H))
  else
    let i := ix ((t-1)/44)
    let j := ix ((t-1)/11)
    let g := item (t-1)
    decide (i ≠ 3 ∧ i ≠ j ∧ g ∈ Y j ∧ val i (Y i) + val i U < val i ((Y j).erase g))

def check : ℕ → ℕ → ℕ → Bag → Table → Bool
  | 0, _, _, _, _ => false
  | d+1, b, k, U, Y =>
    let t := (b >>> (16*k)) % 65536
    if t < 133 then stop t U Y
    else
      let g := item (t-133)
      let a := 1 + 4 * ((t-133)/11)
      decide (g ∈ U) && decide (∀ i : I, check d b (a+i.val) (U.erase g) (put Y i g) = true)

lemma sound {σ : Plan} (ok : legal (bundle_of σ)) (d b k : ℕ) (U : Bag)
    (cert : check d b k U (cut (bundle_of σ) U) = true) : outcome (bundle_of σ) := by
  induction d generalizing k U with
  | zero => simp [check] at cert
  | succ d ih =>
    rw [check] at cert
    dsimp only at cert
    split at cert
    · unfold stop at cert
      split at cert
      · obtain ⟨rfl,h⟩ := of_decide_eq_true cert
        simpa [outcome,cut] using h
      have bad := of_decide_eq_true cert
      let t := (b >>> (16*k)) % 65536
      let i := ix ((t-1)/44)
      let j := ix ((t-1)/11)
      let g := item (t-1)
      have le := ok i bad.1 j bad.2.1 g (mem_sdiff.mp bad.2.2.1).1
      have sub : ((cut (bundle_of σ) U j).erase g) ⊆ (bundle_of σ j).erase g :=
        erase_subset_erase _ sdiff_subset
      have low : val i ((cut (bundle_of σ) U j).erase g) ≤ val i ((bundle_of σ j).erase g) :=
        sum_le_sum_of_subset sub
      exact (not_lt_of_ge (low.trans (le.trans (upper _ U i))) bad.2.2.2).elim
    · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at cert
      let g := item (((b >>> (16*k)) % 65536)-133)
      have child := cert.2 (σ g)
      rw [extend] at child
      exact ih _ _ child

lemma replay {σ : Plan} (ok : legal (bundle_of σ)) {B : Bag} (sub : B ⊆ bundle_of σ 3)
    {b : ℕ} (cert : check 12 b 0 (univ \ B) (start B) = true) :
    outcome (bundle_of σ) := by
  apply sound ok 12 b 0 (univ \ B)
  have eq : cut (bundle_of σ) (univ \ B) = start B := by
    funext i
    ext x
    by_cases hx : x ∈ B
    · have h : σ x = 3 := (mem_filter.mp (sub hx)).2
      by_cases e : i = 3 <;> simp [start,cut,bundle_of,hx,h,e,eq_comm]
    · by_cases e : i = 3 <;> simp [start,cut,bundle_of,hx,e]
  rw [eq]
  exact cert


def cores : Finset Bag := {{4,5,6}, {4,5,7}, {4,6,7}, {5,6,7}, {5,6,8}, {5,7,8}, {6,7,8}, {5,6,9}, {5,7,9}, {6,7,9}, {4,5,8,9}, {4,6,8,9}, {4,7,8,9}}

def code0 : ℕ := 0x26002600260043002600430026022400540046000f00540026002600150209002600260014020400260026001301f80026004b0026004a002600260026006200260026002601d800260026002600620054004b01c20061005401e201cc01b60026021801ec01aa0054004401980054007f001a0067007f00260020002601850026001f002601800026001e00260174007f01680064007f002600260026006500260026002601540026002600260148007f013c006500650026002600260036002600260026012800260026006d006b00260026006c0112002600260026003600260026006d0036007f00fc00f100350054011c010600e5007f00d90064007f00540156012a00c7002600260026003500260026002600b9007f00ad007f005900540054009b002e0054018e00bd00910087
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4200 in
lemma ck0 : check 12 code0 0 (univ \ {4,5,6}) (start {4,5,6}) = true := by decide +kernel

def code1 : ℕ := 0x2600260065006500260026006500f100260026006500e5002600260065006500260026002600ca002600c500650065007f00b900650065007f00d8006500ac00520052009b005200520052009100520087
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4200 in
lemma ck1 : check 12 code1 0 (univ \ {4,5,7}) (start {4,5,7}) = true := by decide +kernel

def code2 : ℕ := 0x540048002600440026004b007e00440054004801cc0044007e004301d401be002600430026004300260043002601ab002600260014007e00260026001101950026004b007e007e007d0026000f007e002600260015016f0026016a0014007e007e004b007e007e0054017f015e0153007e019d018701450026002600260043002600430133004300540043012700430026004b0014007e0054004801110032007e004b007e002d0054004800fb002d007e0119010300ed005401ae013500dd002600430026007e007e00cc007e007e007b00bc007e007e0054004300260032007e00ab007e007e0054009b007e007e007e00d300b200910087
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4200 in
lemma ck2 : check 12 code2 0 (univ \ {4,6,7}) (start {4,6,7}) = true := by decide +kernel

def code3 : ℕ := 0x7f00290065007f00540054009b005400540054009100540087
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4200 in
lemma ck3 : check 12 code3 0 (univ \ {5,6,7}) (start {5,6,7}) = true := by decide +kernel

def code4 : ℕ := 0x2b002a002a0062002a002a002a0112002a002a002a01050054004400f30054007f002a002a007f007f002a00650065002b002a002a0036002a002a002a00d0007f00c30064007f002a00dd00d200b1007f002a002a005900540054009b002e005400e900a700910087
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4200 in
lemma ck4 : check 12 code4 0 (univ \ {5,6,8}) (start {5,6,8}) = true := by decide +kernel

def code5 : ℕ := 0x2b002a002a0065007f00ba00650065002a002a006500ac00560056009b005600560056009100560087
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4200 in
lemma ck5 : check 12 code5 0 (univ \ {5,7,8}) (start {5,7,8}) = true := by decide +kernel

def code6 : ℕ := 0x2b004c002a0082002b002a00150082007e004c00820082008300f700820082002a0112010700f10082002a002a00e2002b002a001500820054004800d000320083004c008200820054004800ba002d0082004300c100ab0054004400d2009b00820091008200820087
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4200 in
lemma ck6 : check 12 code6 0 (univ \ {6,7,8}) (start {6,7,8}) = true := by decide +kernel

def code7 : ℕ := 0x2b002b002b0061002b002b002b0111002b002b002b01050054004400f30054007f002b002b007f007f002b00650065002b002b002b0035002b002b002b00cf007f00c30064007f002b00dd00d200b1007f002b002b005900540054009b002e007f00e900a700910087
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4200 in
lemma ck7 : check 12 code7 0 (univ \ {5,6,9}) (start {5,6,9}) = true := by decide +kernel

def code8 : ℕ := 0x2b002b002b0065007f00b900650065002b002b006500ac00570057009b005700570057009100570087
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4200 in
lemma ck8 : check 12 code8 0 (univ \ {5,7,9}) (start {5,7,9}) = true := by decide +kernel

def code9 : ℕ := 0x2b004b002b008300540048017f004400830043002b0171002b004b002b0083002b002b001400830025004600830083002600470143004b0083013900830083002b015e015301320083002b002b0124002b002b002b00430054004301110043002b002b001400830054004800fb00320083004b008300830054004800e5002d0083010300ed00d700540161011400c70083002b00830083007b00b1008300830083002b008300830054009b00830083008300bd00a700910087
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4200 in
lemma ck9 : check 12 code9 0 (univ \ {6,7,9}) (start {6,7,9}) = true := by decide +kernel

def code10 : ℕ := 0x57002600260057002600260026013100570057011f005700260026006b00570026002600260110002600260065006500260026006500fa002600260026005700260026006b006400570057006b005a002600e400d900ce005700fe00e800bc005700570059006000260026002600ad00570057009b00570057011500b200910087
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4200 in
lemma ck10 : check 12 code10 0 (univ \ {4,5,8,9}) (start {4,5,8,9}) = true := by decide +kernel

def code11 : ℕ := 0x26004a00260044002600430026015d002600260026007e002600260026014700260043002600430026004a00260034007e004a007e002d007e01310126011b0026014b01350109007e0026007e007e007e00260065007e007e0026007e007e007e00e4007e007e002600f300e800d2007e0026007e007e007e0026007e007e007e002e007e0034007e00ad007e005a002600bc00b1009b007e00ff00c800910087
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4200 in
lemma ck11 : check 12 code11 0 (univ \ {4,6,8,9}) (start {4,6,8,9}) = true := by decide +kernel

def code12 : ℕ := 0x2600490026005e005700480026013b002600260026012f0057004800260032002600430119002d00570044011f0109002600260069005e007e0026006400f8007e002600650065007e0026006a003300260026002600d8007e00cc0064005a002600e800dd00bc007e002600260059007e002600260059005700a6009b002e007e00ff00b200910087
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4200 in
lemma ck12 : check 12 code12 0 (univ \ {4,7,8,9}) (start {4,7,8,9}) = true := by decide +kernel

def code13 : ℕ := 0x57005700840057002c002c002c005e002c002c002c019e002c002c002c019200570048002c0032002c00460000002d002d0047016f002d002c00490165005a00570048015c002d002c0043017c015000570044018201400084002c006a005e002c002c006901300084002c002c01240084002c00650065002c002c002c0033002c002c002c0104002c00000067005a008400eb0068005a008400e1006a005a005700d80069002d008400f8006400cc002c0114010900bc0084002c002c00590084002c002c0059005700a6009b002e01a4013600b200910087
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4200 in
lemma ck13 : check 12 code13 0 (univ \ A) (start A) = true := by decide +kernel

lemma pin {σ : Plan} (ok : legal (bundle_of σ)) {B : Bag} (sub : B ⊆ bundle_of σ 3)
    (hb : B ∈ cores ∨ B = A) : outcome (bundle_of σ) := by
  simp only [cores, mem_insert, mem_singleton] at hb
  rcases hb with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|rfl
  · exact replay ok sub ck0
  · exact replay ok sub ck1
  · exact replay ok sub ck2
  · exact replay ok sub ck3
  · exact replay ok sub ck4
  · exact replay ok sub ck5
  · exact replay ok sub ck6
  · exact replay ok sub ck7
  · exact replay ok sub ck8
  · exact replay ok sub ck9
  · exact replay ok sub ck10
  · exact replay ok sub ck11
  · exact replay ok sub ck12
  · exact replay ok sub ck13

lemma misses : ∀ B ∈ cores, ¬ B ⊆ A := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4200 in
lemma partition : ∀ X ∈ R.powerset, (∃ B ∈ cores, B ⊆ X) ∨
    (∃ B ∈ cores, B ⊆ R \ X) := by decide +kernel


lemma avoids {σ : Plan} (ok : legal (bundle_of σ)) {B : Bag} (hb : B ∈ cores)
    (sub : B ⊆ bundle_of σ 3) : False := by
  exact misses B hb (sub.trans (pin ok sub (.inl hb)).1.subset)

lemma uncovered {σ ρ : Plan} (ok : legal (bundle_of σ)) (ok' : legal (bundle_of ρ)) :
    ¬ A ∪ H.erase 3 ⊆ bundle_of σ 3 ∪ bundle_of ρ 3 := by
  intro sub
  have hr : R ⊆ A ∪ H.erase 3 := by decide
  have x : R ∩ bundle_of σ 3 ∈ R.powerset := mem_powerset.mpr inter_subset_left
  rcases partition _ x with ⟨B,hb,hm⟩ | ⟨B,hb,hm⟩
  · exact avoids ok hb (hm.trans inter_subset_right)
  · apply avoids ok' hb
    intro g hg
    obtain ⟨mem,out⟩ := mem_sdiff.mp (hm hg)
    exact (mem_union.mp (sub (hr mem))).resolve_left fun h => out (mem_inter.mpr ⟨mem,h⟩)

-- A vacancy missing g gets at most its intersection with R and the
-- entire complement of R except for g.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4200 in
lemma costs : ∀ X ∈ R.powerset, (∃ B ∈ cores, B ⊆ X) ∨
    ∀ g ∈ A, g ∉ X → val 3 X + val 3 ((univ \ R).erase g) < val 3 A := by decide +kernel

lemma best {σ : Plan} (ok : legal (bundle_of σ)) (hne : bundle_of σ 3 ≠ A) :
    val 3 (bundle_of σ 3) < val 3 A := by
  have ha : ¬ A ⊆ bundle_of σ 3 := fun s => hne (pin ok s (.inr rfl)).1
  obtain ⟨g,hg,hout⟩ := not_subset.mp ha
  have x : R ∩ bundle_of σ 3 ∈ R.powerset := mem_powerset.mpr inter_subset_left
  rcases costs _ x with ⟨B,hb,hm⟩ | h
  · exact (avoids ok hb (hm.trans inter_subset_right)).elim
  refine lt_of_le_of_lt ?_ (h g hg (fun h' => hout (mem_inter.mp h').2))
  have sub : bundle_of σ 3 ⊆ R ∩ bundle_of σ 3 ∪ (univ \ R).erase g := by
    intro y hy
    by_cases hr : y ∈ R
    · exact mem_union_left _ (mem_inter.mpr ⟨hr,hy⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨by rintro rfl; contradiction,
        mem_sdiff.mpr ⟨mem_univ _,hr⟩⟩)
  have dis : Disjoint (R ∩ bundle_of σ 3) ((univ \ R).erase g) :=
    disjoint_left.mpr fun _ h₁ h₂ =>
      (mem_sdiff.mp (mem_of_mem_erase h₂)).2 (mem_inter.mp h₁).1
  unfold val
  rw [← sum_union dis]
  exact sum_le_sum_of_subset sub

def u (i : I) (g : G) : ℝ := w i g
lemma pos (i : I) (g : G) : 0 < u i g := by
  have h : ∀ k : I, ∀ x : G, 0 < w k x := by decide +kernel
  unfold u
  exact_mod_cast h i g

def witness : Plan := ![0,0,1,2,2,2,2,3,3,3,3]
def complete : Plan := ![0,0,1,1,3,3,2,2,2,3,3]
lemma vacant : bundle_of witness 3 = A := by decide +kernel
lemma yes : ∀ i : I, i ≠ 3 → ∀ j : I, i ≠ j → ∀ g ∈ bundle_of witness j,
    val i ((bundle_of witness j).erase g) < val i (bundle_of witness i) := by decide +kernel
lemma full : ∀ i j : I, i ≠ j → ∀ g ∈ bundle_of complete j,
    val i ((bundle_of complete j).erase g) < val i (bundle_of complete i) := by decide +kernel

lemma transfer {v : I → G → ℝ}
    (pres : ∀ i S T, additive_valuation (u i) S < additive_valuation (u i) T →
        additive_valuation (v i) S < additive_valuation (v i) T)
    (i : I) (S T : Bag) (h : val i S < val i T) :
    additive_valuation (v i) S < additive_valuation (v i) T := by
  apply pres
  unfold additive_valuation u
  unfold val at h
  exact_mod_cast h

lemma back {v : I → G → ℝ}
    (pres : ∀ i S T, val i S < val i T →
        additive_valuation (v i) S < additive_valuation (v i) T)
    {σ : Plan} (ok : ∀ i, i ≠ 3 → efx_seated v σ i) : legal (bundle_of σ) := by
  intro i hi j hj g hg
  exact le_of_not_gt (fun h => (not_lt_of_ge (ok i hi j hj g hg)) (pres i _ _ h))
end FreeThree

theorem efx_three_helpers_two_vacancy_obstruction :
    let A : Finset (Fin 11) := {7,8,9,10}
    let S : Finset (Fin 11) := {4,5,6}
    ∃ u : Fin 4 → Fin 11 → ℝ, (∀ i g, 0 < u i g) ∧
      (∀ i (z : Fin 11 → ℤ), (∑ g, (z g : ℝ) * u i g) = 0 → z = 0) ∧
      (∃ σ, is_efx_goods u σ) ∧ efx_vacancy u 3 A ∧
      (∀ B, efx_vacancy u 3 B → A ⊆ B → B = A) ∧
      (∀ B, efx_vacancy u 3 B → B ≠ A →
        additive_valuation (u 3) B < additive_valuation (u 3) A) ∧
      additive_valuation (u 3) A < additive_valuation (u 3) S ∧
      (∀ σ : Fin 11 → Fin 4, bundle_of σ 3 = A → (∀ i, i ≠ 3 → efx_seated u σ i) →
        ∃ j, j ≠ 3 ∧ 3 ∈ bundle_of σ j ∧ (bundle_of σ j).erase 3 = S) ∧
      (∀ B C, efx_vacancy u 3 B → efx_vacancy u 3 C → ¬ A ∪ S ⊆ B ∪ C) := by
  dsimp only
  obtain ⟨v,hv,hi,hpres,_⟩ := efx_integer_independent_perturbation
    FreeThree.u FreeThree.pos 1 one_pos
  have ht := FreeThree.transfer hpres
  refine ⟨v,fun i g => (hv i g).1,hi,⟨FreeThree.complete,?_⟩,
    ⟨FreeThree.witness,FreeThree.vacant,?_⟩,?_,?_,?_,?_,?_⟩
  · intro i j hij g hg
    exact (ht i _ _ (FreeThree.full i j hij g hg)).le
  · intro i hi j hij g hg
    exact (ht i _ _ (FreeThree.yes i hi j hij g hg)).le
  · rintro B ⟨σ,rfl,h⟩ hsub
    exact (FreeThree.pin (FreeThree.back ht h) hsub (.inr rfl)).1
  · rintro B ⟨σ,rfl,h⟩ hne
    exact ht 3 _ _ (FreeThree.best (FreeThree.back ht h) hne)
  · exact ht 3 _ _ (by decide +kernel)
  · intro σ he h
    have hs : FreeThree.A ⊆ bundle_of σ 3 := he.symm.subset
    rcases (FreeThree.pin (FreeThree.back ht h) hs (.inr rfl)).2 with h₁ | h₂
    · refine ⟨1,by decide,?_,?_⟩ <;> rw [h₁] <;> decide
    · refine ⟨2,by decide,?_,?_⟩ <;> rw [h₂] <;> decide
  · rintro B C ⟨σ,rfl,h⟩ ⟨ρ,rfl,h'⟩
    have e : ({4,5,6} : Finset (Fin 11)) = FreeThree.H.erase 3 := by decide
    rw [e]
    exact FreeThree.uncovered (FreeThree.back ht h) (FreeThree.back ht h')
