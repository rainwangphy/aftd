import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicSeparateExteriors
import AFTD.Kb.GameTheoryEconomics.EpistemicDirectedOfRemovableSupport
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfPrescribedTarget
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.ReefxWithOnePossibleEnvy
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.Tcs.Bit

/-!
# epistemic_prescribed_price_chain

Topic: fair_division   Node: 8741c575fb6e

Provenance: original. Related work: IN-3936, OP-4721. Joint epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Compare arXiv:2604.18216 Section 5. See state/campaigns/monotone_goods_eefx_and_reefx/levels-3936.md

For each nonnegative real L there exist three monotone real utility rows v, each zero at the empty set, on nine goods, with no ordinary EFX partition (¬ Exact (v 0) (v 1) (v 2)). Whenever Q,H,K partition the goods and 1 from H and 2 from K each cover Q, v 0 Q is at most 85 + L + L². Some Q attaining this value satisfies TwoReservations.Holds v Q, and there also exist H,K with Split Q H K and agents 1 and 2 accepting H and K respectively. In a joint allocation (complete, is_alpha_eefx_allocation v 1 and is_reefx_allocation v) agent 0 has value at most 65 + L, reduced to at most 60 if Mutual v σ holds, meaning 1 and 2 cover each other. A joint allocation attains 65 + L with agents 0 and 1 accepting their own bundles and 2 covering the bundle of 0. Another joint allocation attains 60 with Mutual, with 0 accepting her bundle and 1 covering the bundle of 0. Covering means weak preference for the held bundle to every one-good deletion of the compared bundle. Acceptance means covering both others. TwoReservations.Holds v Q requires a complete EEFX allocation giving 0 exactly Q in which 0 and 2 accept their holdings and 1 covers Q, and a possibly different complete REEFX allocation giving 0 exactly Q in which 0 and 2 accept their holdings and 1 covers the holding of 2.
-/

namespace PriceChain
open Finset EpistemicTriple
open CutFailure (code remove swept sweep bound bit unique)
set_option maxHeartbeats 48000000
set_option maxRecDepth 5000

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0xd7d6d6d2d0cfcfced0cfcfcecdccccc6b9b7b7b6b5b4b4aeb5b4b4ae8a898988b9b7b7b6b5b4b4aeb5b4b4ae8a8989889c999996929191909291919087868639d5a6a6a583808051838080517a737342a4a3a35276747450767474507572722fa4a3a35276747450767474507572722f6862624f6761613d6761613d66585829d4d3d3d1cbcacac7cbcacac7c9c8c8c4acababa8a2a1a1a0a2a1a1a085848456acababa8a2a1a1a0a2a1a1a0858484569897979578494934784949343a35352b9493935e5c4545405c4545404e2121195b46463c47434337474343371e0f0f095b46463c47434337474343371e0f0f09542020141d0c0c081d0c0c081c070706c5c3c3c2c1c0c0bac1c0c0ba9d818153b3b2b2afb1b0b0adb1b0b0ad827f7f2db3b2b2afb1b0b0adb1b0b0ad827f7f2d9b8e8e4d8f8d8d3b8f8d8d3b7e7d7d138c8b8b4c716f6f48716f6f48706e6e256d6b6b4b6c6a6a306c6a6a30696363236d6b6b4b6c6a6a306c6a6a30696363236560602a645f5f24645f5f245d555511bfbebebbbdbcbcb8bdbcbcb87c4a4a1baaa9a9a79f9e9e9a9f9e9e9a7b32320daaa9a9a79f9e9e9a9f9e9e9a7b32320d794444187733331777333317363131035a5959413e2e2e2c3e2e2e2c1612120a573f3f382827272628272726150e0e02573f3f382827272628272726150e0e02221f1f101a0b0b041a0b0b0405010100 else if i.val = 1 then 0xd7d6d6d3cecdcdcccecdcdccbfb7b7a9cbcacac9c0acacaac0acacaabeababa8cbcacac9c0acacaac0acacaabeababa8c8c7c7b4a5a3a393a5a3a393a4a2a230d5d4d4d29d9c9c999d9c9c998d8b8b89c6c5c5b99b9a9a989b9a9a988c888839c6c5c5b99b9a9a989b9a9a988c888839b2b1b1b0908f8f8e908f8f8e8a3c3c2f8583838279787862797878626c66664a777676756463636164636361605f5f2a777676756463636164636361605f5f2a737272715857573b5857573b312b2b28706f6f46544c4c1e544c4c1e4d424213534444125143431151434311403e3e0c534444125143431151434311403e3e0c5217170920151507201515071b080804d1d0d0cfa7979795a7979795a6969694c4c3c3baa1929291a19292919f818150c4c3c3baa1929291a19292919f818150b6b5b5b3a07d7d7ca07d7d7c9e45451cc2c1c1bb87868684878686847b7a7a25bdbcbcb8807f7f7e807f7f7e74272722bdbcbcb8807f7f7e807f7f7e74272722afaeaead6b6a6a4b6b6a6a4b3524241a6e6d6d496967674869676748686565195e5c5c3f5d5b5b385d5b5b385a5959185e5c5c3f5d5b5b385d5b5b385a5959185641413d5537373655373736100f0f0a4f4747234e33331d4e33331d342c2c033a2e2e0e322d2d0d322d2d0d292626013a2e2e0e322d2d0d322d2d0d29262601211616061f1414051f1414050b020200 else 0xd7d6d6d3cecdcdcccecdcdcccbcacac4bab8b8b7b08e8e8cb08e8e8caf8d8d8bbab8b8b7b08e8e8cb08e8e8caf8d8d8ba4747456a3737340a37373409e70703ad5d4d4d28483837d8483837d6e6d6d6cb6b5b5aa7a7979787a7979786867675fb6b5b5aa7a7979787a7979786867675f5b5858555a5757325a575732592c2c2bd1d0d0cfc9c8c8c5c9c8c8c5c7c6c6c2a8a7a796948a8a89948a8a8986858534a8a7a796948a8a89948a8a89868585349371713f9065653b9065653b4d4949296353533e4f4747124f474712351a1a11624a4a204b46460e4b46460e2318180c624a4a204b46460e4b46460e2318180c4c44441f4542420d4542420d21151508c3c1c1c0bfbebebbbfbebebbbdbcbcb9b4b3b3aba2888887a28888879f82825eb4b3b3aba2888887a28888879f82825ea1727233a0646430a06464309d3d3d1eb2b1b1ac7f7e7e7c7f7e7e7c6b6a6a69aeadada977767675777676755d5c5c48aeadada977767675777676755d5c5c485452522f512d2d24512d2d242822221da6a5a59a9c9b9b999c9b9b998166663798979795917b7b3c917b7b3c8036363198979795917b7b3c917b7b3c80363631926f6f178f5050108f50501013070706614e4e164127270a4127270a1c191904603939142e2626092e2626091b0f0f03603939142e2626092e2626091b0f0f03433838052a2525022a2525020b010100 : ℕ) >>> (8*s)) % 256

def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0xd6d3d3d1cfcecec7cfcecec7ccc8c8c4b7b6b6afb4b0b0adb4b0b0ad89888856b7b6b6afb4b0b0adb4b0b0ad898888569b9797959190903d9190903d867d7d2ba6a5a55e80747450807474507572722fa37474507572723d7572723d72636329a37474507572723d7572723d726363296761613d665f5f29665f5f295d555511d3d1d1c7cac8c8c4cac8c8c4c8c4c456aba9a9a7a1a0a09aa1a0a09a8456562baba9a9a7a1a0a09aa1a0a09a8456562b979595347735352b7735352b36313106935e5e414e4343374e4343372119190a5743433843373726433737261c0e0e065743433843373726433737261c0e0e06221f1f101c0b0b061c0b0b0607060600c3c2c2bbc0bcbcb8c0bcbcb8827f7f2db2b0b0adb0adad9ab0adad9a7f7d7d23b2b0b0adb0adad9ab0adad9a7f7d7d238f8d8d3b8d7d7d248d7d7d247d5555118b6f6f4b706e6e30706e6e306e6363236c6a6a386a6363266a636326635555116c6a6a386a6363266a63632663555511645f5f245f5555115f55551155111100bebcbcb8bcb8b89abcb8b89a7b32320da9a7a79a9e9a9a269e9a9a2636313103a9a7a79a9e9a9a269e9a9a263631310377333317363131043631310431030300594141382e2c2c262e2c2c26150e0e023f38382627262604272626040e0202003f38382627262604272626040e0202001f1010040b0404000b04040001000000 else if i.val = 1 then 0xd6d4d4d2cdccccaacdccccaabeababa8cac9c9babeababa8beababa8aba8a850cac9c9babeababa8beababa8aba8a850c7b5b5b3a4a2a28ea4a2a28ea245452fd4d2d2bb9c9a9a989c9a9a988c898939c5bcbcb89a98988e9a98988e8a3e3e2fc5bcbcb89a98988e9a98988e8a3e3e2fb1b0b0ad8f8e8e4b8f8e8e4b3c2f2f1a8382827578676761786767616865652a767575716361613b6361613b5f595928767575716361613b6361613b5f5959287271713d573b3b36573b3b362b28280a6f4c4c235143431d5143431d423e3e0c52434311433e3e0d433e3e0d3e26260452434311433e3e0d433e3e0d3e262604211616071f1414051f1414050b040400d0cfcfbba6969694a69696949f949450c3bcbcb8a091917ea091917e9e595922c3bcbcb8a091917ea091917e9e595922b5b3b3ad9e7c7c4b9e7c7c4b4524241ac1bcbcb88684847e8684847e7a2c2c22bcb8b8ad7f7e7e4b7f7e7e4b3526261abcb8b8ad7f7e7e4b7f7e7e4b3526261aaeadad4b6a4b4b1a6a4b4b1a241a1a006d6767486865653868656538655959185d5b5b3d5b5959365b5959365926260a5d5b5b3d5b5959365b5959365926260a553d3d363736360a3736360a0f0a0a004e33331d342d2d0d342d2d0d2c262601322d2d0d2d2626052d26260526020200322d2d0d2d2626052d262605260202001f141405140505001405050002000000 else 0xd6d4d4d2cdccccc5cdccccc5cac6c6c2b8b7b7abaf8d8d8baf8d8d8b9f8b8b5fb8b7b7abaf8d8d8baf8d8d8b9f8b8b5fa3737355a070703ba070703b9d49492bd4d2d2ac837e7e7c837e7e7c6d6c6c69b5adada97978787579787875675f5f48b5adada97978787579787875675f5f485a5757325942422b5942422b2c2b2b1dd0cfcfc5c8c6c6c2c8c6c6c2c6c2c237a79797959189893c9189893c85494931a79797959189893c9189893c85494931926f6f3b8f5050298f50502949292908624e4e204b4646114b4646112319190c6046461f4642420d4642420d211515086046461f4642420d4642420d211515084542420d422525084225250815080800c1c0c0bbbebcbcb9bebcbcb9bcb9b969b3adada9a0878775a08787759d5e5e48b3adada9a0878775a08787759d5e5e48a06f6f309d5050249d5050243d22221db1adada97e7c7c757e7c7c756a696948ada9a97576757548767575485c48481dada9a97576757548767575485c48481d523838242d25251d2d25251d221d1d00a59b9b999b99993c9b99993c803737319795953c8f5050318f505031363131069795953c8f5050318f505031363131068f50501050252506502525060b060600603939142e2626092e2626091b0f0f03433838092a2525032a2525030f030300433838092a2525032a2525030f03030038252502250202002502020001000000 : ℕ) >>> (8*s)) % 256

def yesF (i : Fin 3) (s : ℕ) : Bool :=
  (if i.val = 1 then 0xfffffffffffffffffffffffffffffffffffffffffffffffffffeeeeeeeee8880fffffffffffffffefffffffffffffffefffefffefffefff0feeeeeeeeeee8880 else 0xfffffffffffffffffffffffffffffffffffffffffffffffffee8fee8fee8fee8fffffffffffffffffffffffffffffffeffffffffffffeee0eee0eee0eee0eee0 : ℕ).testBit s

def paid (s : ℕ) : Bool := (0x100000000000000070117111f111f7fff00000000000000010000000100010117000100070007177f177f1fff1fffffff : ℕ).testBit s

def yesR (i : Fin 3) (s : ℕ) : Bool :=
  (if i.val = 1 then 0x100000001000100070117111f111f7fff00000000000000010000011101110777000101110111177f177f1fff1fffffff else 0x100000001000100010117111f111f7fff00000000000000010000000700070117000101170117111f177f1fff1fffffff : ℕ).testBit s

lemma cert : ∀ i : Fin 3, ∀ s : Fin 512,
    (cut i s ≤ val i s) ∧
    (∀ g : Fin 9, s.val.testBit g.val = true →
      val i (s.val ^^^ 2^g.val) ≤ cut i s) ∧
    (cut i s = 0 ∨ ∃ g : Fin 9, s.val.testBit g.val = true ∧
      val i (s.val ^^^ 2^g.val) = cut i s) := by decide +kernel

noncomputable def row (i : Fin 3) (S : Bag 9) : ℝ := val i (code S)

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

lemma safe (i : Fin 3) (S T : Bag 9) :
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

lemma seat (i : Fin 3) (P Q C : Bag 9) :
    Seat (row i) P Q C ↔ sees i (code P) (code Q) (code C) = true := by
  simp [Seat,safe,sees]



noncomputable def bonus (L t : ℝ) : ℝ := if 85 ≤ t then t + L + L^2 else if 65 ≤ t then t + L else t
noncomputable def profile (L : ℝ) (i : Fin 3) (S : Bag 9) : ℝ :=
  bonus L (row i S)

variable {L : ℝ}

lemma cmp (hL : 0 ≤ L) (x y : ℝ) : bonus L x ≤ bonus L y ↔ x ≤ y := by
  unfold bonus
  have nn := sq_nonneg L
  split_ifs <;> constructor <;> intro <;> linarith

lemma valid (hL : 0 ≤ L) (i) :
    is_monotone_valuation (profile L i) ∧ profile L i ∅ = 0 := by
  have e : code (∅ : Bag 9) = 0 := unique (by decide) (by decide +kernel)
  have z : val i 0 = 0 := by fin_cases i <;> decide +kernel
  have zero : profile L i ∅ = 0 := by
    unfold profile row
    rw [e,z]
    norm_num [bonus]
  exact ⟨⟨zero.ge,fun S T sub => (cmp hL _ _).mpr ((mono i).2 S T sub)⟩,zero⟩

lemma covers (hL : 0 ≤ L) (i : Fin 3) (S T : Bag 9) :
    Safe (profile L i) S T ↔ cut i (code T) ≤ val i (code S) := by
  rw [← safe]
  simp only [Safe,profile,cmp hL]

lemma accepts (hL : 0 ≤ L) (i : Fin 3) (P Q C : Bag 9) :
    Seat (profile L i) P Q C ↔ sees i (code P) (code Q) (code C) = true := by
  simp [Seat,covers hL,sees]

def audit (q h k : ℕ) : Bool :=
  (!sees 1 h q k || yesF 1 h) &&
  (!sees 2 k q h || yesF 2 k) &&
  (!(cut 1 q ≤ val 1 h && cut 2 q ≤ val 2 k) || (paid q && val 0 q ≤ 85)) &&
  (!(cut 0 h ≤ val 0 q && cut 2 h ≤ val 2 k) || yesR 1 h) &&
  (!(cut 0 k ≤ val 0 q && cut 1 k ≤ val 1 h) || yesR 2 k) &&
  (!(sees 0 q h k && sees 1 h q k && sees 2 k q h)) &&
  (!(paid q && yesF 1 h && yesF 2 k && yesR 1 h && yesR 2 k) ||
      (val 0 q ≤ 65 && (!(cut 1 k ≤ val 1 h && cut 2 h ≤ val 2 k) || val 0 q ≤ 60)))

lemma check_all : sweep audit 9 0 0 0 = true := by decide +kernel

variable {Q H K : Bag 9}

lemma bounds (hL : 0 ≤ L) (s : Split Q H K) :
    (Seat (profile L 1) H Q K → yesF 1 (code H) = true) ∧
    (Seat (profile L 2) K Q H → yesF 2 (code K) = true) ∧
    (Safe (profile L 1) H Q → Safe (profile L 2) K Q → paid (code Q) = true ∧ val 0 (code Q) ≤ 85) ∧
    (Safe (profile L 0) Q H → Safe (profile L 2) K H → yesR 1 (code H) = true) ∧
    (Safe (profile L 0) Q K → Safe (profile L 1) H K → yesR 2 (code K) = true) ∧
    (Seat (profile L 0) Q H K → Seat (profile L 1) H Q K → Seat (profile L 2) K Q H → False) ∧
    (paid (code Q) = true → yesF 1 (code H) = true → yesF 2 (code K) = true →
      yesR 1 (code H) = true → yesR 2 (code K) = true →
      val 0 (code Q) ≤ 65 ∧
      (Safe (profile L 1) H K → Safe (profile L 2) K H → val 0 (code Q) ≤ 60)) := by
  have w := swept s audit check_all
  simp only [accepts hL,covers hL]
  simp [audit] at w
  grind

lemma from_cert {u : Row 9} {S : Bag 9} (e : is_alpha_eefx_bundle u 3 1 S) :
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




def Mutual (v : Fin 3 → Row 9) (σ : Fin 9 → Fin 3) : Prop :=
  Safe (v 1) (bundle_of σ 1) (bundle_of σ 2) ∧ Safe (v 2) (bundle_of σ 2) (bundle_of σ 1)

lemma paidMax (hL : 0 ≤ L) (s : Split Q H K)
    (a : Safe (profile L 1) H Q) (b : Safe (profile L 2) K Q) :
    profile L 0 Q ≤ 85 + L + L^2 := by
  have w := ((bounds hL s).2.2.1 a b).2
  have v : row 0 Q ≤ 85 := by unfold row; exact_mod_cast w
  have u := (cmp hL _ _).mpr v
  change bonus L (row 0 Q) ≤ _
  exact u.trans_eq (by norm_num [bonus])

lemma loss (hL : 0 ≤ L) (σ : Fin 9 → Fin 3)
    (f : is_alpha_eefx_allocation (profile L) 1 σ) (r : is_reefx_allocation (profile L) σ) :
    profile L 0 (bundle_of σ 0) ≤ 65 + L ∧
      (Mutual (profile L) σ → profile L 0 (bundle_of σ 0) ≤ 60) := by
  obtain ⟨τ,a,b⟩ := r 0
  have s := TwoReservations.presented τ
  rw [a] at s
  have p := ((bounds hL s).2.2.1 (b 1 (by decide)) (b 2 (by decide))).1
  obtain ⟨_,_,u,z⟩ := from_cert (f 1)
  obtain ⟨_,_,v,t⟩ := from_cert (f 2)
  obtain ⟨δ,d,e⟩ := r 1
  obtain ⟨γ,g,j⟩ := r 2
  have x := TwoReservations.presented δ
  rw [d] at x
  have y := TwoReservations.presented γ
  rw [g] at y
  have lo := (bounds hL (TwoReservations.presented σ)).2.2.2.2.2.2 p
    ((bounds hL u.swap).1 z) ((bounds hL v.swap.last).2.1 t)
    ((bounds hL x).2.2.2.1 (e 0 (by decide)) (e 2 (by decide)))
    ((bounds hL y).2.2.2.2.1 (j 0 (by decide)) (j 1 (by decide)))
  constructor
  · have w : row 0 (bundle_of σ 0) ≤ 65 := by unfold row; exact_mod_cast lo.1
    exact ((cmp hL _ _).mpr w).trans_eq (by norm_num [bonus])
  intro m
  have h := lo.2 m.1 m.2
  have w : row 0 (bundle_of σ 0) ≤ 60 := by unfold row; exact_mod_cast h
  exact ((cmp hL _ _).mpr w).trans_eq (by norm_num [bonus])

lemma top (hL : 0 ≤ L) :
    ∃ Q, profile L 0 Q = 85 + L + L^2 ∧ TwoReservations.Holds (profile L) Q ∧
      ∃ H K, Split Q H K ∧ Seat (profile L 1) H Q K ∧ Seat (profile L 2) K Q H := by
  let Q : Bag 9 := {0,7}
  have cQ : code Q = 129 := unique (by decide) (by decide +kernel)
  let P : Bag 9 := {5,6,8}
  have cP : code P = 352 := unique (by decide) (by decide +kernel)
  let Z : Bag 9 := {1,2,3,4}
  have cZ : code Z = 30 := unique (by decide) (by decide +kernel)
  let U : Bag 9 := {1,4,7}
  have cU : code U = 146 := unique (by decide) (by decide +kernel)
  let V : Bag 9 := {0,2,3}
  have cV : code V = 13 := unique (by decide) (by decide +kernel)
  let H : Bag 9 := {4,5,6}
  have cH : code H = 112 := unique (by decide) (by decide +kernel)
  let K : Bag 9 := {1,2,3,8}
  have cK : code K = 270 := unique (by decide) (by decide +kernel)
  let B : Bag 9 := {4,5,6,8}
  have cB : code B = 368 := unique (by decide) (by decide +kernel)
  let C : Bag 9 := {1,2,3}
  have cC : code C = 14 := unique (by decide) (by decide +kernel)
  have s : Split Q P Z := by unfold Split; decide +kernel
  have d : Split Q H K := by unfold Split; decide +kernel
  have v : Split P U V := by unfold Split; decide +kernel
  have f : Seat (profile L 1) P U V := by rw [accepts hL,cP,cU,cV]; decide +kernel
  refine ⟨Q,?_,epistemic_separate_exteriors (profile L) s ?_ ?_ ?_
    (EpistemicSupport.cert v f) d ?_ ?_ ?_,B,C,?_,?_,?_⟩
  · have a : val 0 (code Q) = 85 := by rw [cQ]; decide +kernel
    unfold profile row
    rw [a]
    norm_num [bonus]
  · rw [accepts hL,cQ,cP,cZ]; decide +kernel
  · rw [covers hL,cP,cQ]; decide +kernel
  · rw [accepts hL,cZ,cQ,cP]; decide +kernel
  · rw [accepts hL,cQ,cH,cK]; decide +kernel
  · rw [covers hL,cH,cK]; decide +kernel
  · rw [accepts hL,cK,cQ,cH]; decide +kernel
  · unfold Split; decide +kernel
  · rw [accepts hL,cB,cQ,cC]; decide +kernel
  · rw [accepts hL,cC,cQ,cB]; decide +kernel

lemma center (hL : 0 ≤ L) :
    ∃ σ : Fin 9 → Fin 3, is_alpha_eefx_allocation (profile L) 1 σ ∧
      is_reefx_allocation (profile L) σ ∧ profile L 0 (bundle_of σ 0) = 65 + L ∧
      Seat (profile L 0) (bundle_of σ 0) (bundle_of σ 1) (bundle_of σ 2) ∧
      Seat (profile L 1) (bundle_of σ 1) (bundle_of σ 0) (bundle_of σ 2) ∧
      Safe (profile L 2) (bundle_of σ 2) (bundle_of σ 0) := by
  let Q : Bag 9 := {2,3,4,5}
  have cQ : code Q = 60 := unique (by decide) (by decide +kernel)
  let H : Bag 9 := {1,6,8}
  have cH : code H = 322 := unique (by decide) (by decide +kernel)
  let K : Bag 9 := {0,7}
  have cK : code K = 129 := unique (by decide) (by decide +kernel)
  let U : Bag 9 := {2,3,4,5,8}
  have cU : code U = 316 := unique (by decide) (by decide +kernel)
  let V : Bag 9 := {1,6}
  have cV : code V = 66 := unique (by decide) (by decide +kernel)
  let P : Bag 9 := {0,2,3,5}
  have cP : code P = 45 := unique (by decide) (by decide +kernel)
  let C : Bag 9 := {4,7}
  have cC : code C = 144 := unique (by decide) (by decide +kernel)
  have s : Split Q H K := by unfold Split; decide +kernel
  have d : Split P H C := by unfold Split; decide +kernel
  have z : Seat (profile L 0) Q H K := by rw [accepts hL,cQ,cH,cK]; decide +kernel
  have a : Seat (profile L 1) H Q K := by rw [accepts hL,cH,cQ,cK]; decide +kernel
  have b : Safe (profile L 2) K Q := by rw [covers hL,cK,cQ]; decide +kernel
  have w : Split K U V := by unfold Split; decide +kernel
  have e : Seat (profile L 2) K U V := by rw [accepts hL,cK,cU,cV]; decide +kernel
  have x : Safe (profile L 0) P H := by rw [covers hL,cP,cH]; decide +kernel
  have y : Safe (profile L 2) C H := by rw [covers hL,cC,cH]; decide +kernel
  obtain ⟨σ,q,h,k⟩ := realize s
  obtain ⟨τ,p,t,c⟩ := realize d
  refine ⟨σ,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> dsimp
    · rw [q]; exact EpistemicSupport.cert s z
    · rw [h]; exact EpistemicSupport.cert s.swap a
    · rw [k]; exact EpistemicSupport.cert w e
  · intro i
    fin_cases i <;> dsimp
    · refine ⟨σ,rfl,?_⟩
      intro j hj
      rw [q]
      fin_cases j <;> simp [h,k] at hj ⊢
      · exact a.1
      · exact b
    · refine ⟨τ,t.trans h.symm,?_⟩
      intro j hj
      rw [h]
      fin_cases j <;> simp [p,c] at hj ⊢
      · exact x
      · exact y
    · refine ⟨σ,rfl,?_⟩
      intro j hj
      rw [k]
      fin_cases j <;> simp [q,h] at hj ⊢
      · exact z.2
      · exact a.2
  · have l : val 0 (code Q) = 65 := by rw [cQ]; decide +kernel
    unfold profile row
    rw [q,l]
    norm_num [bonus]
  rw [q,h,k]
  exact ⟨z,a,b⟩

lemma lower (hL : 0 ≤ L) :
    ∃ σ : Fin 9 → Fin 3, is_alpha_eefx_allocation (profile L) 1 σ ∧
      is_reefx_allocation (profile L) σ ∧ profile L 0 (bundle_of σ 0) = 60 ∧
      Mutual (profile L) σ ∧ Seat (profile L 0) (bundle_of σ 0) (bundle_of σ 1) (bundle_of σ 2) ∧
      Safe (profile L 1) (bundle_of σ 1) (bundle_of σ 0) := by
  let Q : Bag 9 := {2,3,5,8}
  have cQ : code Q = 300 := unique (by decide) (by decide +kernel)
  let H : Bag 9 := {0,1,4}
  have cH : code H = 19 := unique (by decide) (by decide +kernel)
  let K : Bag 9 := {6,7}
  have cK : code K = 192 := unique (by decide) (by decide +kernel)
  let U : Bag 9 := {2,3,8}
  have cU : code U = 268 := unique (by decide) (by decide +kernel)
  let V : Bag 9 := {0,1,4,5}
  have cV : code V = 51 := unique (by decide) (by decide +kernel)
  let P : Bag 9 := {0,1,7}
  have cP : code P = 131 := unique (by decide) (by decide +kernel)
  let C : Bag 9 := {4,6}
  have cC : code C = 80 := unique (by decide) (by decide +kernel)
  have s : Split Q H K := by unfold Split; decide +kernel
  have d : Split Q P C := by unfold Split; decide +kernel
  have z : Seat (profile L 0) Q H K := by rw [accepts hL,cQ,cH,cK]; decide +kernel
  have a : Seat (profile L 1) H Q K := by rw [accepts hL,cH,cQ,cK]; decide +kernel
  have b : Safe (profile L 2) K H := by rw [covers hL,cK,cH]; decide +kernel
  have w : Split K U V := by unfold Split; decide +kernel
  have e : Seat (profile L 2) K U V := by rw [accepts hL,cK,cU,cV]; decide +kernel
  have x : Safe (profile L 1) P Q := by rw [covers hL,cP,cQ]; decide +kernel
  have y : Safe (profile L 2) C Q := by rw [covers hL,cC,cQ]; decide +kernel
  obtain ⟨σ,f,r,q,h,k,_⟩ := joint_epistemic_of_prescribed_target (profile L) Q H K P C s z a.2 b
    (Or.inl a.1) (EpistemicSupport.cert s.swap a) (EpistemicSupport.cert w e) d x y
  refine ⟨σ,f,r,?_,?_⟩
  · have l : val 0 (code Q) = 60 := by rw [cQ]; decide +kernel
    unfold profile row
    rw [q,l]
    norm_num [bonus]
  unfold Mutual
  rw [q,h,k]
  exact ⟨⟨a.2,b⟩,z,a.1⟩

end PriceChain
open EpistemicTriple PriceChain

theorem epistemic_prescribed_price_chain (L : ℝ) (hL : 0 ≤ L) :
    ∃ v : Fin 3 → Row 9, (∀ i, is_monotone_valuation (v i) ∧ v i ∅ = 0) ∧
      ¬ Exact (v 0) (v 1) (v 2) ∧
      (∀ Q H K, Split Q H K → Safe (v 1) H Q → Safe (v 2) K Q → v 0 Q ≤ 85 + L + L^2) ∧
      (∃ Q, v 0 Q = 85 + L + L^2 ∧ TwoReservations.Holds v Q ∧
        ∃ H K, Split Q H K ∧ Seat (v 1) H Q K ∧ Seat (v 2) K Q H) ∧
      (∃ σ : Fin 9 → Fin 3, is_alpha_eefx_allocation v 1 σ ∧ is_reefx_allocation v σ ∧
        v 0 (bundle_of σ 0) = 65 + L ∧
        Seat (v 0) (bundle_of σ 0) (bundle_of σ 1) (bundle_of σ 2) ∧
        Seat (v 1) (bundle_of σ 1) (bundle_of σ 0) (bundle_of σ 2) ∧
        Safe (v 2) (bundle_of σ 2) (bundle_of σ 0)) ∧
      (∃ σ : Fin 9 → Fin 3, is_alpha_eefx_allocation v 1 σ ∧ is_reefx_allocation v σ ∧
        v 0 (bundle_of σ 0) = 60 ∧ Mutual v σ ∧
        Seat (v 0) (bundle_of σ 0) (bundle_of σ 1) (bundle_of σ 2) ∧
        Safe (v 1) (bundle_of σ 1) (bundle_of σ 0)) ∧
      ∀ σ : Fin 9 → Fin 3, is_alpha_eefx_allocation v 1 σ → is_reefx_allocation v σ →
        v 0 (bundle_of σ 0) ≤ 65 + L ∧ (Mutual v σ → v 0 (bundle_of σ 0) ≤ 60) := by
  refine ⟨profile L,valid hL,?_,fun _ _ _ => paidMax hL,PriceChain.top hL,
    PriceChain.center hL,PriceChain.lower hL,loss hL⟩
  rintro ⟨Q,H,K,s,x,y,z⟩
  exact (bounds hL s).2.2.2.2.2.1 x y z
