import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicDirectedOfRemovableSupport
import AFTD.Kb.GameTheoryEconomics.ReefxWithOnePossibleEnvy
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfPrescribedTarget
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.Tcs.Bit

/-!
# epistemic_joint_price_gap

Topic: fair_division   Node: e81dc963abbb

Provenance: original. Related work: IN-3936, OP-4721. Joint epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Compare arXiv:2604.18216 Section 5. See state/campaigns/monotone_goods_eefx_and_reefx/levels-3936.md

For every real parameter L with 0 ≤ L, there exists a profile v of three real-valued rows on eight goods, each satisfying is_monotone_valuation and having value zero on the empty set, with all the following properties. There is no ordinary EFX partition, that is, ¬ Exact (v 0) (v 1) (v 2). Every bundle S has v 0 S ≤ 108 + L. There exists a complete allocation σ with is_alpha_eefx_allocation v 1 σ and v 0 (bundle_of σ 0) equal to 108 + L. There also exists a possibly different complete allocation σ with is_reefx_allocation v σ and v 0 (bundle_of σ 0) equal to 108 + L. There exists at least one allocation satisfying both is_alpha_eefx_allocation v 1 and is_reefx_allocation v. For every allocation σ satisfying both these predicates, v 0 (bundle_of σ 0) is at most 39.
-/

namespace PriceSimultaneous
open Finset EpistemicTriple
open CutFailure (code remove swept sweep bound bit unique)
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0xd9b366cd9162add9162add8fdfa4d92a532d90202ad90202ad8f1e22d92a532d90202ad90202ad8f1e22d91e3afd8e5ca5d8e5ca5d8ddb8fd9b366cd9060a9d9060a9d8f5ea0d922430d8f9f1ed8f9f1ed8edd95d922430d8f9f1ed8f9f1ed8edd95d91a32ed8e1c12d8e1c12d899307d9b366cc11222bc11222baac588dcd264acb4e9d27b4e9d27465cb85cd264acb4e9d27b4e9d27465cb85c4a140a3e60c093e60c093258b04d9b366cba74e9cba74e9ca63870cc90e1a1846cd9a846cd9a2220403c90e1a1846cd9a846cd9a2220403b64c986284080128408011608100 else if i.val = 1 then 0xd74e9c2c322432c322432af1221fd1366c1bb162afbb162afa8edd9ad1366c1bb162afbb162afa8edd9ac72a534b2f9f27b2f9f277078f11d342837bf1a330bf1a330ab0e19ccb2e5b5b4fdfadb4fdfad9ee9d15cb2e5b5b4fdfadb4fdfad9ee9d15b7264b3b0f5ea5b0f5ea5464080ed5468b9c11e3a8c11e3a8ad0200fcd32626b8f1e17b8f1e1762b160bcd32626b8f1e17b8f1e1762b160bc4850995260c165260c161a3060acf3a736bca9505bca9505a481002c8b970956891045689104486cd81c8b970956891045689104486cd813a50a08264890326489030e18300 else 0xd74e9c6c3264b4c3264b4aef1e30d13a743bb162b2bb162b2a8e5caed13a743bb162b2bb162b2a8e5caec72e59fb2f9f17b2f9f176e74e91d3468c4bf1e3b3bf1e3b3aae9d2fcb32642b4eddb1b4eddb1a0e1c27cb32642b4eddb1b4eddb1a0e1c27b72a51eb08910fb08910f2c54a8cd54a936c122423c122423aca141bcd366a9b8fdf9ab8fdf9a5670e19cd366a9b8fdf9ab8fdf9a5670e19c50200982f5e8482f5e841c18303cf3e7b5bc95293bc95293302c58ac8a951458912125891212201c385c8a951458912125891212201c3855a99308428100142810011a08100 : ℕ) >>> (7*s)) % 128

def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0xd9b366cd91222bd91222bd8f5ea2d9264b0d8f9f27d8f9f27d8edd95d9264b0d8f9f27d8f9f27d8edd95d91a32ed8e1c12d8e1c12d899307d9b366cd8f9f20d8f9f20d8edd95d91a32ed8edd9ad8edd9ad899307d91a32ed8edd9ad8edd9ad899307d8e1c12d899307d8993074c1c380d9b366cbae9d27bae9d27a65cb8cc90e1a7849d39a849d39a3258b04c90e1a7849d39a849d39a3258b04b660c093258b043258b042c10200d9b3621a670e1aa670e1a2230603b68509a3668d033668d03160c180b68509a3668d033668d03160c1802840801200810020081000400000 else if i.val = 1 then 0xd5468c1c11e3b0c11e3b0ad0e19ccd32635b8fdfadb8fdfad9ee9d15cd32635b8fdfadb8fdfad9ee9d15c5264b3b0f5ea5b0f5ea5464488ecf3a736bd0e1adbd0e1ada4e9d15c9264b3b0f5ea5b0f5ea5746cd8ec9264b3b0f5ea5b0f5ea5746cd8eb0f5ea57a9528e7a9528e2038700cf3a736bd02017bd02017a4b160bc8f1e1978b161678b1616586cd8ac8f1e1978b161678b1616586cd8a5264c963058b0a3058b0a1828500c8d9b09a489104a489104486cd815c89108486cd83486cd8336183005c89108486cd83486cd8336183002848903241830024183000c00000 else 0xd54a944c122433c122433ace9d2fcd366c2b8fdfb1b8fdfb1a0e1c27cd366c2b8fdfb1b8fdfb1a0e1c27c52a51eb0f5e91b0f5e913a54a8ccf3e7c2bceddb1bceddb1a0e1c27c92a531b0e1c27b0e1c27709d38cc92a531b0e1c27b0e1c27709d38cb09930f448100c448100c2a30600cf3e7b5bcfdf9bbcfdf9b5670e19c90201a82f5e9982f5e993864c85c90201a82f5e9982f5e993864c8582f5e887a810037a810031a0c180c8d5a945891212589121220285055a99312488100548810051a142805a99312488100548810051a142804c81001400810040081000400000 : ℕ) >>> (7*s)) % 128

def yesF (i : Fin 3) (s : ℕ) : Bool :=
  (if i.val = 0 then 0xfffffffffffffffefffffffffffffffefffefffefffeeeeefffefff8fff8e880 else if i.val = 1 then 0xfffffffffffffffffffffffffffffffffffefffefffefff8feeeeeeeeeeeeee0 else 0xfffffffffffffffffffffffffffffeeeffffffffffffeee0fff8fff8fff8eee0 : ℕ).testBit s

def paid (s : ℕ) : Bool := (0x10000000100010117000101170117177f1117111f111f7fff : ℕ).testBit s

lemma cert : ∀ i : Fin 3, ∀ s : Fin 256,
    (cut i s ≤ val i s) ∧
    (∀ g : Fin 8, s.val.testBit g.val = true →
      val i (s.val ^^^ 2^g.val) ≤ cut i s) ∧
    (cut i s = 0 ∨ ∃ g : Fin 8, s.val.testBit g.val = true ∧
      val i (s.val ^^^ 2^g.val) = cut i s) := by decide +kernel

noncomputable def row (i : Fin 3) (S : Bag 8) : ℝ := val i (code S)

lemma mono (i : Fin 3) : is_monotone_valuation (row i) := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  intro S T st
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases e : T ⊆ S
    · rw [Subset.antisymm st e]
    obtain ⟨a,ht,hs⟩ := not_subset.mp e
    have sub : S ⊆ T.erase a := by
      intro b hb
      exact mem_erase.mpr ⟨by rintro rfl; exact hs hb,st hb⟩
    apply (ih _ (erase_ssubset ht) sub).trans
    have u := cert i ⟨code T,bound _⟩
    have d := (u.2.1 a ((bit _ _).mpr ht)).trans u.1
    unfold row
    rw [remove ht]
    exact Nat.cast_le.mpr d

lemma safe (i : Fin 3) (S T : Bag 8) :
    Safe (row i) S T ↔ cut i (code T) ≤ val i (code S) := by
  have h := cert i ⟨code T,bound _⟩
  constructor
  · intro ok
    rcases h.2.2 with e|⟨g,hg,e⟩
    · exact e.le.trans (Nat.zero_le _)
    have w := (bit T g).mp hg
    have l := Nat.cast_le (α := ℝ) |>.mp (show (val i (code (T.erase g)) : ℝ) ≤ ↑(val i (code S)) from ok _ w)
    rw [remove w] at l
    exact e.ge.trans l
  · intro ok g hg
    unfold row
    rw [remove hg]
    exact Nat.cast_le.mpr ((h.2.1 g ((bit T g).mpr hg)).trans ok)

def sees (i : Fin 3) (x y z : ℕ) : Bool :=
  decide (cut i y ≤ val i x) && decide (cut i z ≤ val i x)

lemma seat (i : Fin 3) (P Q C : Bag 8) :
    Seat (row i) P Q C ↔ sees i (code P) (code Q) (code C) = true := by
  simp [Seat,safe,sees]



noncomputable def bonus (L t : ℝ) : ℝ := if 108 ≤ t then t + L else t
noncomputable def profile (L : ℝ) (i : Fin 3) (S : Bag 8) : ℝ :=
  bonus L (row i S)

variable {L : ℝ}

lemma cmp (hL : 0 ≤ L) (x y : ℝ) : bonus L x ≤ bonus L y ↔ x ≤ y := by
  unfold bonus
  split_ifs <;> constructor <;> intro <;> linarith

lemma valid (hL : 0 ≤ L) (i) :
    is_monotone_valuation (profile L i) ∧ profile L i ∅ = 0 := by
  have e : code (∅ : Bag 8) = 0 := unique (by decide) (by decide +kernel)
  have z : val i 0 = 0 := by fin_cases i <;> decide +kernel
  have zero : profile L i ∅ = 0 := by
    unfold profile row
    rw [e,z]
    norm_num [bonus]
  exact ⟨⟨zero.ge,fun S T sub => (cmp hL _ _).mpr ((mono i).2 S T sub)⟩,zero⟩

lemma covers (hL : 0 ≤ L) (i : Fin 3) (S T : Bag 8) :
    Safe (profile L i) S T ↔ cut i (code T) ≤ val i (code S) := by
  rw [← safe]
  simp only [Safe,profile,cmp hL]

lemma accepts (hL : 0 ≤ L) (i : Fin 3) (P Q C : Bag 8) :
    Seat (profile L i) P Q C ↔ sees i (code P) (code Q) (code C) = true := by
  simp [Seat,covers hL,sees]

def audit (q h k : ℕ) : Bool :=
  (!sees 1 h q k || yesF 1 h) &&
  (!sees 2 k q h || yesF 2 k) &&
  (!(cut 1 q ≤ val 1 h && cut 2 q ≤ val 2 k) || paid q) &&
  (!(sees 0 q h k && sees 1 h q k && sees 2 k q h)) &&
  (!(paid q && yesF 1 h && yesF 2 k) || val 0 q ≤ 39)

lemma check_all : sweep audit 8 0 0 0 = true := by decide +kernel

variable {Q H K : Bag 8}

lemma bounds (hL : 0 ≤ L) (s : Split Q H K) :
    (Seat (profile L 1) H Q K → yesF 1 (code H) = true) ∧
    (Seat (profile L 2) K Q H → yesF 2 (code K) = true) ∧
    (Safe (profile L 1) H Q → Safe (profile L 2) K Q → paid (code Q) = true) ∧
    (Seat (profile L 0) Q H K → Seat (profile L 1) H Q K → Seat (profile L 2) K Q H → False) ∧
    (paid (code Q) = true → yesF 1 (code H) = true → yesF 2 (code K) = true →
      val 0 (code Q) ≤ 39) := by
  have w := swept s audit check_all
  simp only [accepts hL,covers hL]
  simp [audit] at w
  grind

lemma presented {m : ℕ} (σ : Fin m → Fin 3) :
    Split (bundle_of σ 0) (bundle_of σ 1) (bundle_of σ 2) := by
  intro g
  simp only [bundle_of, mem_filter, mem_univ, true_and]
  generalize σ g = i
  fin_cases i <;> decide


lemma from_cert {u : Row 8} {S : Bag 8} (e : is_alpha_eefx_bundle u 3 1 S) :
    ∃ U V, Split S U V ∧ Seat u S U V := by
  obtain ⟨W,dis,all,ok⟩ := e
  simp only [one_mul] at ok
  refine ⟨W 0,W 1,?_,ok 0,ok 1⟩
  intro g
  have hj (i) (h : g ∈ W i) : g ∉ S := by
    have w := mem_biUnion.mpr ⟨i,mem_univ _,h⟩
    rw [all] at w
    exact (mem_sdiff.mp w).2
  refine ⟨?_,fun t h => hj _ h t,fun t h => hj _ h t,fun u => disjoint_left.mp (dis 0 1 (by decide)) u⟩
  by_cases h : g ∈ S
  · exact Or.inl h
  have w : g ∈ univ.biUnion W := by rw [all]; simp [h]
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp w
  right
  fin_cases i <;> tauto



lemma loss (hL : 0 ≤ L) (σ : Fin 8 → Fin 3)
    (f : is_alpha_eefx_allocation (profile L) 1 σ) (r : is_reefx_allocation (profile L) σ) :
    profile L 0 (bundle_of σ 0) ≤ 39 := by
  obtain ⟨τ,a,b⟩ := r 0
  have s := presented τ
  rw [a] at s
  have p := (bounds hL s).2.2.1 (b 1 (by decide)) (b 2 (by decide))
  obtain ⟨_,_,u,z⟩ := from_cert (f 1)
  obtain ⟨_,_,v,t⟩ := from_cert (f 2)
  have lo := (bounds hL (presented σ)).2.2.2.2 p ((bounds hL u.swap).1 z)
    ((bounds hL v.swap.last).2.1 t)
  have small : row 0 (bundle_of σ 0) ≤ 39 := by unfold row; exact_mod_cast lo
  unfold profile bonus
  rw [if_neg (show ¬ 108 ≤ row 0 (bundle_of σ 0) from by linarith)]
  exact small

lemma cap (hL : 0 ≤ L) (S : Bag 8) : profile L 0 S ≤ 108 + L := by
  have top : ∀ s : Fin 256, val 0 s ≤ 108 := by decide +kernel
  have le : row 0 S ≤ 108 := by
    unfold row
    have k : val 0 (code S) ≤ 108 := top ⟨code S,bound S⟩
    exact_mod_cast k
  unfold profile bonus
  split <;> linarith

lemma best (L : ℝ) {Q : Bag 8} (x : val 0 (code Q) = 108) :
    profile L 0 Q = 108 + L := by
  unfold profile row
  rw [x]
  norm_num [bonus]

lemma winF (hL : 0 ≤ L) :
    ∃ σ : Fin 8 → Fin 3, is_alpha_eefx_allocation (profile L) 1 σ ∧
      profile L 0 (bundle_of σ 0) = 108 + L := by
  let Q : Bag 8 := {0,1,7}
  have cQ : code Q = 131 := unique (by decide) (by decide +kernel)
  let H : Bag 8 := {2,6}
  have cH : code H = 68 := unique (by decide) (by decide +kernel)
  let K : Bag 8 := {3,4,5}
  have cK : code K = 56 := unique (by decide) (by decide +kernel)
  let U : Bag 8 := {4,5,7}
  have cU : code U = 176 := unique (by decide) (by decide +kernel)
  let V : Bag 8 := {0,1,3}
  have cV : code V = 11 := unique (by decide) (by decide +kernel)
  let W : Bag 8 := {2,6,7}
  have cW : code W = 196 := unique (by decide) (by decide +kernel)
  let T : Bag 8 := {0,1}
  have cT : code T = 3 := unique (by decide) (by decide +kernel)
  have s : Split Q H K := by unfold Split; decide +kernel
  obtain ⟨σ,q,h,k⟩ := realize s
  refine ⟨σ,?_,?_⟩
  · intro i
    fin_cases i <;> dsimp
    · rw [q]
      apply EpistemicSupport.cert s
      rw [accepts hL,cQ,cH,cK]
      decide +kernel
    · rw [h]
      apply EpistemicSupport.cert (K := U) (Q := V)
      · unfold Split; decide +kernel
      rw [accepts hL,cH,cU,cV]
      decide +kernel
    · rw [k]
      apply EpistemicSupport.cert (K := W) (Q := T)
      · unfold Split; decide +kernel
      rw [accepts hL,cK,cW,cT]
      decide +kernel
  rw [q]
  apply best
  rw [cQ]
  decide +kernel

lemma winR (hL : 0 ≤ L) :
    ∃ σ : Fin 8 → Fin 3, is_reefx_allocation (profile L) σ ∧
      profile L 0 (bundle_of σ 0) = 108 + L := by
  let Q : Bag 8 := {2,3,4,5}
  have cQ : code Q = 60 := unique (by decide) (by decide +kernel)
  let H : Bag 8 := {7}
  have cH : code H = 128 := unique (by decide) (by decide +kernel)
  let K : Bag 8 := {0,1,6}
  have cK : code K = 67 := unique (by decide) (by decide +kernel)
  let P : Bag 8 := {1,6}
  have cP : code P = 66 := unique (by decide) (by decide +kernel)
  let C : Bag 8 := {0,7}
  have cC : code C = 129 := unique (by decide) (by decide +kernel)
  have s : Split Q H K := by unfold Split; decide +kernel
  have d : Split Q P C := by unfold Split; decide +kernel
  have z : Seat (profile L 0) Q H K := by rw [accepts hL,cQ,cH,cK]; decide +kernel
  have a : Safe (profile L 1) H K := by rw [covers hL,cH,cK]; decide +kernel
  have b : Safe (profile L 2) K H := by rw [covers hL,cK,cH]; decide +kernel
  have x : Safe (profile L 1) P Q := by rw [covers hL,cP,cQ]; decide +kernel
  have y : Safe (profile L 2) C Q := by rw [covers hL,cC,cQ]; decide +kernel
  obtain ⟨σ,q,h,k⟩ := realize s
  obtain ⟨τ,t,p,c⟩ := realize d
  refine ⟨σ,?_,?_⟩
  · intro i
    fin_cases i <;> dsimp
    · refine ⟨τ,t.trans q.symm,?_⟩
      intro j hj
      rw [q]
      fin_cases j <;> simp [p,c] at hj ⊢
      · exact x
      · exact y
    · refine ⟨σ,rfl,?_⟩
      intro j hj
      rw [h]
      fin_cases j <;> simp [q,k] at hj ⊢
      · exact z.1
      · exact b
    · refine ⟨σ,rfl,?_⟩
      intro j hj
      rw [k]
      fin_cases j <;> simp [q,h] at hj ⊢
      · exact z.2
      · exact a
  rw [q]
  apply best
  rw [cQ]
  decide +kernel

lemma both (hL : 0 ≤ L) :
    ∃ σ : Fin 8 → Fin 3, is_alpha_eefx_allocation (profile L) 1 σ ∧
      is_reefx_allocation (profile L) σ := by
  let Q : Bag 8 := {0,1,2}
  have cQ : code Q = 7 := unique (by decide) (by decide +kernel)
  let H : Bag 8 := {3,7}
  have cH : code H = 136 := unique (by decide) (by decide +kernel)
  let K : Bag 8 := {4,5,6}
  have cK : code K = 112 := unique (by decide) (by decide +kernel)
  let P : Bag 8 := {3,5,6}
  have cP : code P = 104 := unique (by decide) (by decide +kernel)
  let C : Bag 8 := {4,7}
  have cC : code C = 144 := unique (by decide) (by decide +kernel)
  let U : Bag 8 := {2,3,7}
  have cU : code U = 140 := unique (by decide) (by decide +kernel)
  let T : Bag 8 := {0,1}
  have cT : code T = 3 := unique (by decide) (by decide +kernel)
  have s : Split Q H K := by unfold Split; decide +kernel
  have d : Split Q P C := by unfold Split; decide +kernel
  have z : Seat (profile L 0) Q H K := by rw [accepts hL,cQ,cH,cK]; decide +kernel
  have a : Seat (profile L 1) H Q K := by rw [accepts hL,cH,cQ,cK]; decide +kernel
  have b : Safe (profile L 2) K H := by rw [covers hL,cK,cH]; decide +kernel
  have x : Safe (profile L 1) P Q := by rw [covers hL,cP,cQ]; decide +kernel
  have y : Safe (profile L 2) C Q := by rw [covers hL,cC,cQ]; decide +kernel
  have w : Split K U T := by unfold Split; decide +kernel
  have e : Seat (profile L 2) K U T := by rw [accepts hL,cK,cU,cT]; decide +kernel
  obtain ⟨σ,f,r,_⟩ := joint_epistemic_of_prescribed_target (profile L) Q H K P C s z a.2 b
    (Or.inl a.1) (EpistemicSupport.cert s.swap a) (EpistemicSupport.cert w e) d x y
  exact ⟨σ,f,r⟩

end PriceSimultaneous
open EpistemicTriple PriceSimultaneous

theorem epistemic_joint_price_gap (L : ℝ) (hL : 0 ≤ L) :
    ∃ v : Fin 3 → Row 8, (∀ i, is_monotone_valuation (v i) ∧ v i ∅ = 0) ∧
      ¬ Exact (v 0) (v 1) (v 2) ∧
      (∀ S, v 0 S ≤ 108 + L) ∧
      (∃ σ : Fin 8 → Fin 3, is_alpha_eefx_allocation v 1 σ ∧ v 0 (bundle_of σ 0) = 108 + L) ∧
      (∃ σ : Fin 8 → Fin 3, is_reefx_allocation v σ ∧ v 0 (bundle_of σ 0) = 108 + L) ∧
      (∃ σ : Fin 8 → Fin 3, is_alpha_eefx_allocation v 1 σ ∧ is_reefx_allocation v σ) ∧
      ∀ σ : Fin 8 → Fin 3, is_alpha_eefx_allocation v 1 σ → is_reefx_allocation v σ →
        v 0 (bundle_of σ 0) ≤ 39 := by
  refine ⟨profile L,valid hL,?_,cap hL,winF hL,winR hL,both hL,loss hL⟩
  rintro ⟨Q,H,K,s,x,y,z⟩
  exact (bounds hL s).2.2.2.1 x y z
