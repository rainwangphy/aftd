import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicDirectedOfRemovableSupport
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# epistemic_independent_payment_failure

Topic: fair_division   Node: cbbc9694026a

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. The candidate payment family cannot always tolerate replacing a by an independent payer, even with the actual divider free to accept just its own holding. Experiments 100375, 100382, 100427, 100506, 100529, 100530, 100531.

There exist four nonnegative monotone real valuations a,b,c,p on ten goods. The triple a,b,c admits no ordinary EFX allocation. Call a partition H,K,Q of all goods admissible when b accepts K, c accepts Q, a on H covers K and a has a three-agent EEFX certificate at factor one for H. There is an admissible partition with a second partition P,C,Q of all goods using the same Q, such that a on P and b on C both cover Q. However there is no admissible partition with a partition P,C,Q of all goods using that same Q in which p on P and b on C both cover Q. The independent row p replaces a only in this last comparison. Covering another bundle means weakly preferring the held bundle to every one-good deletion of that bundle. Accepting means covering both other bundles in the partition.
-/

namespace IndependentPay
open Finset EpistemicTriple
open CutFailure (code remove swept sweep bound unique)
set_option maxHeartbeats 25500000
set_option maxRecDepth 5000

def val (i : Fin 4) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6218c6318c6318c6318c6318c6318c6318c6318c62d8c6318c6318c6318c62d8c6318c6308c6308b1818c6318c6318c6318c6298c6318c6308c6308c6278c6318c6308c6308c6278c6308c6298c629108418c62d8c6258c6258bde58c6258c6258c6257bde58c6258c6258c6257bde5888400000000000000008c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6218c6318c6318c6318c6308c6318c6318c6318c62b8c6318c6318c6318c62b8c6318c6308c6308a9418c6318c6318c6318c6208c6318c62f8c62f8c6208c6318c62f8c62f8c6208c62f8bde98bde9000008c62d8c6258c6258b5a08c6248bde48bde46b5a08c6248bde48bde46b5a0688400000000000000008c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6218c6318c6318c6318c6308c6318c6318c6318c62b8c6318c6318c6318c62b8c6318c6308c6308a9418c6318c6318c6318c6208c6318c62f8c62f8c6208c6318c62f8c62f8c6208c62f8bde98bde9000008c62d8c6258c6258b5a08c6248bde48bde46b5a08c6248bde48bde46b5a0688400000000000000008c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631842018c6318c6318c6318c6298c6318c6308c6308a5238c6318c6308c6308a5238c6308c2108c210498c18c6318c6308c6308c6208c6318c62b8c62b8c6208c6318c62b8c62b8c6208c62e8318983189000008bde58a9458a9457a9408a5245a1045a10451ce08a5245a1045a10451ce020840000000000000000
    else if i.val = 1 then 0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde07bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bded7bde77bde77b5a07bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdea7bdef7bdef7bdef7bdea7bdef7bde27bde2084207bded7bde47bde4698c27bde47b5a47b5a4318c07bde47b5a47b5a4318c07b5a06b5a06b5a0084207bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde07bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdee7bdef7bdef7bdef7bdee7bded7b9c77b9c77b1807bdef7bdef7bdef7bdec7bdef7bdec7bdec7b5aa7bdef7bdec7bdec7b5aa7bde47bde07bde0084207bdec7bde47bde4688427b5a46b5a46b5a4184207b5a46b5a46b5a4184207b5a06b5a06b5a0084207bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde07bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdee7bdef7bdef7bdef7bdee7bded7b9c77b9c77b1807bdef7bdef7bdef7bdec7bdef7bdec7bdec7b5aa7bdef7bdec7bdec7b5aa7bde47bde07bde0084207bdec7bde47bde4688427b5a46b5a46b5a4184207b5a46b5a46b5a4184207b5a06b5a06b5a0084207bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bded7bde77bde76b5a07bdef7bdef7bdef7bdef7bdef7bdee7bdee7bdee7bdef7bdee7bdee7bdee7bded7ad677ad67494a07bdef7bdef7bdef7bdec7bded7bde97bde97a1087bded7bde97bde97a1087bde47bde07bde0080007bde57b1827b182208427b18062d6062d60180007b18062d6062d60180004a5204a5204a52008000
    else if i.val = 2 then 0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a16b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5aa6b5ad6b5ad6b5ad6b5aa6b5ad6b5a76b5a76b5a16b5ad6b5ad6b5ad6b5ac6b5ad6b5ad6b5ad6b5a06b5ad6b5ad6b5ad6b5a06b5ad6b5a26b5a2421006b5ad6b5ab6b5ab698c66b5ab6b5ab6b5ab000006b5ab6b5ab6b5ab00000614a4294a0294a0000006b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ac6b5ad6b5ad6b5ad6b5ac6b5ad6b5ad6b5ad6b5a16b5ad6b5ad6b5ad6b5ab6b5ad6b5ad6b5ad6b5aa6b5ad6b5ad6b5ad6b5aa6b5ad6b5a76b5a76b1816b5ad6b5ad6b5ad6b5a46b5ad6b5ad6b5ad6b1806b5ad6b5ad6b5ad6b1806b5a66ad616ad61421006b5ad6b18b6b18b68c6262d6b5ad6b5ad6b0000062d6b5ad6b5ad6b00000614a4294a0294a0000006b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ac6b5ad6b5ad6b5ad6b5ac6b5ad6b5ad6b5ad6b5a16b5ad6b5ad6b5ad6b5ab6b5ad6b5ad6b5ad6b5aa6b5ad6b5ad6b5ad6b5aa6b5ad6b5a76b5a76b1816b5ad6b5ad6b5ad6b5a46b5ad6b5ad6b5ad6b1806b5ad6b5ad6b5ad6b1806b5a66ad616ad61421006b5ad6b18b6b18b68c6262d6b5ad6b5ad6b0000062d6b5ad6b5ad6b00000614a4294a0294a0000006b5ad6b5ad6b5ad6b5ac6b5ad6b5ad6b5ad6b5ac6b5ad6b5ad6b5ad6b5ac6b5ad6b5ab6b5ab6b5a16b5ad6b5ad6b5ad6b5a76b5ad6b5a96b5a96b1866b5ad6b5a96b5a96b1866b5a86b1876b187631816b5ad6b5ad6b5ad6a1046b5ad6b5ad6b5ad6a1006b5ad6b5ad6b5ad6a1006b5a06a9406a940421006b18b6a94a6a94a38c626294a5a5295a529000006294a5a5295a5290000000000000000000000000
    else 0x39ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce339ce339ce039ce739ce339ce339ce039ce739ce239ce239ce039ce739ce739ce739ce539ce739ce739ce739ce539ce739ce739ce739ce539ce739ce039ce03908039ce739ce539ce53884239ce539ce339ce30800039ce539ce339ce3080002884228840288400000039ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce439ce739ce539ce539ce539ce739ce239ce239ce039ce739ce239ce239ce039ce739ce239ce2398c039ce739ce739ce739ce539ce739ce739ce739ce239ce739ce739ce739ce239ce739080390803908039ce739ce539ce538840394a2294a0294a008000394a2294a0294a0080001084200000000000000039ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce439ce739ce539ce539ce539ce739ce239ce239ce039ce739ce239ce239ce039ce739ce239ce2398c039ce739ce739ce739ce539ce739ce739ce739ce239ce739ce739ce739ce239ce739080390803908039ce739ce539ce538840394a2294a0294a008000394a2294a0294a0080001084200000000000000039ce739ce739ce739ce539ce739ce739ce739ce439ce739ce739ce739ce439ce739ce739ce739ce339ce739ce439ce439ce039ce739ce239ce2398c039ce739ce239ce2398c039ce739ce239ce2398c039ce739ce739ce739ce539ce739ce739ce739ce039ce739ce739ce739ce039ce739080390802908039ce739ce439ce438000394a0294a0294a008000394a0294a0294a00800010000000000000000000 : ℕ) >>> (5*s)) % 32

def cut (i : Fin 4) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x8c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6218c6318c6318c6318c6308c6318c6318c6318c62b8c6318c6318c6318c62b8c6318c6308c6308a9418c6318c6318c6318c6278c6318c62f8c62f8c6258c6318c62f8c62f8c6258c62f8bde98bde9104208c62d8c6258c6258bde58c6258bde58bde57b5a08c6258bde58bde57b5a0688400000000000000008c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c2018c6318c6318c6318c62b8c6318c6308c6308b5a38c6318c6308c6308b5a38c6308c2108c210518c18c6318c6308c6308c6208c6318c62b8c62b8c6208c6318c62b8c62b8c6208c62e8318983189000008c6258bde58bde57b5a08bde47b5a47b5a469ce08bde47b5a47b5a469ce0208400000000000000008c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c2018c6318c6318c6318c62b8c6318c6308c6308b5a38c6318c6308c6308b5a38c6308c2108c210518c18c6318c6308c6308c6208c6318c62b8c62b8c6208c6318c62b8c62b8c6208c62e8318983189000008c6258bde58bde57b5a08bde47b5a47b5a469ce08bde47b5a47b5a469ce0208400000000000000008c6318c6318c6318c6318c6318c6318c6318c6238c6318c6318c6318c6238c6318c6308c630818c18c6318c6308c6308a9438c6308c2108c21051ce18c6308c2108c21051ce18c2108420184201304208c6318c62b8c62b8c6208c62e8c6298c62989ce08c62e8c6298c62989ce08b9c96252062520000008a9457a9447a94451ce05a10451ce051ce0380005a10451ce051ce03800010000000000000000000
    else if i.val = 1 then 0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde07bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdee7bdef7bdef7bdef7bdee7bded7b9c77b9c77b1807bdef7bdef7bdef7bdec7bdef7bdec7bdec7b5aa7bdef7bdec7bdec7b5aa7bde47bde07bde0084207bdec7bde47bde4698c27b5a46b5a46b5a4304207b5a46b5a46b5a4304207b5a06b5a06b5a0084207bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde77bde77b5a07bdef7bdef7bdef7bdef7bdef7bdee7bdee7bdee7bdef7bdee7bdee7bdee7bded7b5a77b5a7614a07bdef7bdef7bdef7bdec7bded7bdea7bdea7a9487bded7bdea7bdea7a9487bde47bde07bde0084207bde57b5a47b5a4208427b5a46b5a06b5a0184207b5a46b5a06b5a0184206b5a06a5206a520080007bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde77bde77b5a07bdef7bdef7bdef7bdef7bdef7bdee7bdee7bdee7bdef7bdee7bdee7bdee7bded7b5a77b5a7614a07bdef7bdef7bdef7bdec7bded7bdea7bdea7a9487bded7bdea7bdea7a9487bde47bde07bde0084207bde57b5a47b5a4208427b5a46b5a06b5a0184207b5a46b5a06b5a0184206b5a06a5206a520080007bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdee7bdef7bdef7bdef7bdee7bded7bde77bde7694a07bdef7bdef7bdef7bdee7bdee7bdee7bdee7b9c07bdee7bdee7bdee7b9c07b5a75a5205a520280007bdef7bdec7bdec7b1887bde97bde87bde8421007bde97bde87bde8421007bde07a5207a520080007b18262d6262d621884062d605a5205a5200800062d605a5205a520080004a520480004800000000
    else if i.val = 2 then 0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ac6b5ad6b5ad6b5ad6b5ac6b5ad6b5ad6b5ad6b5a16b5ad6b5ad6b5ad6b5ab6b5ad6b5ad6b5ad6b5aa6b5ad6b5ad6b5ad6b5aa6b5ad6b5a76b5a76b1816b5ad6b5ad6b5ad6b5a66b5ad6b5ad6b5ad6b1806b5ad6b5ad6b5ad6b1806b5a66ad616ad61421006b5ad6b5ab6b5ab698c26b5ab6ad6b6ad6b000006b5ab6ad6b6ad6b00000614a4294a0294a0000006b5ad6b5ad6b5ad6b5ac6b5ad6b5ad6b5ad6b5ac6b5ad6b5ad6b5ad6b5ac6b5ad6b5ab6b5ab6b5a16b5ad6b5ad6b5ad6b5aa6b5ad6b5ab6b5ab6b1866b5ad6b5ab6b5ab6b1866b5a86b1876b187631816b5ad6b5ad6b5ad6b1846b5ad6b5ad6b5ad6a1006b5ad6b5ad6b5ad6a1006b5a46a9406a940421006b5ab6ad6b6ad6b38c6262d6b5ad695ad690000062d6b5ad695ad6900000294a02800028000000006b5ad6b5ad6b5ad6b5ac6b5ad6b5ad6b5ad6b5ac6b5ad6b5ad6b5ad6b5ac6b5ad6b5ab6b5ab6b5a16b5ad6b5ad6b5ad6b5aa6b5ad6b5ab6b5ab6b1866b5ad6b5ab6b5ab6b1866b5a86b1876b187631816b5ad6b5ad6b5ad6b1846b5ad6b5ad6b5ad6a1006b5ad6b5ad6b5ad6a1006b5a46a9406a940421006b5ab6ad6b6ad6b38c6262d6b5ad695ad690000062d6b5ad695ad6900000294a02800028000000006b5ad6b5ad6b5ad6b5ac6b5ad6b5ad6b5ad6b5a66b5ad6b5ad6b5ad6b5a66b5ab6b5a76b5a76b1816b5ad6b5aa6b5aa6b1866b5aa6b1896b189631816b5aa6b1896b189631816b1876318163181604206b5ad6b5ad6b5ad6a1026b5ad6b5a96b5a9421006b5ad6b5a96b5a9421006a9405210052100400006ad6a5a9495a949188405a9494a5204a520000005a9494a5204a5200000000000000000000000000
    else 0x39ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce439ce739ce739ce739ce539ce739ce339ce339ce039ce739ce339ce339ce039ce739ce239ce2398c039ce739ce739ce739ce539ce739ce739ce739ce239ce739ce739ce739ce239ce739080390803908039ce739ce539ce53884039ce3394a0394a00800039ce3394a0394a0080002884210000100000000039ce739ce739ce739ce739ce739ce739ce739ce439ce739ce739ce739ce439ce739ce739ce739ce339ce739ce539ce539ce039ce739ce239ce2398c039ce739ce239ce2398c039ce739ce239ce2398c039ce739ce739ce739ce539ce739ce739ce739ce039ce739ce739ce739ce039ce739080390802908039ce739ce439ce438000394a2294a0294a008000394a2294a0294a0080001084000000000000000039ce739ce739ce739ce739ce739ce739ce739ce439ce739ce739ce739ce439ce739ce739ce739ce339ce739ce539ce539ce039ce739ce239ce2398c039ce739ce239ce2398c039ce739ce239ce2398c039ce739ce739ce739ce539ce739ce739ce739ce039ce739ce739ce739ce039ce739080390802908039ce739ce439ce438000394a2294a0294a008000394a2294a0294a0080001084000000000000000039ce739ce739ce739ce539ce739ce739ce739ce339ce739ce739ce739ce339ce739ce339ce3398c039ce739ce439ce4398c039ce739ce239ce2398c039ce739ce239ce2398c039ce2398c0398c03000039ce739ce739ce739ce039ce739ce039ce03908039ce739ce039ce03908039ce029080290802000039ce4394a0394a008000294a0280002800000000294a028000280000000000000000000000000000 : ℕ) >>> (5*s)) % 32

lemma cert : ∀ i : Fin 4, ∀ s : Fin 1024,
    (cut i s ≤ val i s) ∧
    (∀ g : Fin 10, s.val.testBit g.val = true →
      val i (s.val ^^^ 2^g.val) ≤ cut i s) ∧
    (cut i s = 0 ∨ ∃ g : Fin 10, s.val.testBit g.val = true ∧
      val i (s.val ^^^ 2^g.val) = cut i s) := by decide +kernel

noncomputable def row (i : Fin 4) (S : Bag 10) : ℝ := val i (code S)

lemma mono (i : Fin 4) : is_monotone_valuation (row i) := by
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
    have d := (u.2.1 a ((CutFailure.bit _ _).mpr ht)).trans u.1
    unfold row
    rw [remove ht]
    exact Nat.cast_le.mpr d

lemma safe (i : Fin 4) (S T : Bag 10) :
    Safe (row i) S T ↔ cut i (code T) ≤ val i (code S) := by
  have h := cert i ⟨code T,bound _⟩
  constructor
  · intro ok
    rcases h.2.2 with e|⟨g,hg,e⟩
    · exact e.le.trans (Nat.zero_le _)
    have w := (CutFailure.bit T g).mp hg
    have l := Nat.cast_le (α := ℝ) |>.mp (show (val i (code (T.erase g)) : ℝ) ≤ ↑(val i (code S)) from ok _ w)
    rw [remove w] at l
    exact e.ge.trans l
  · intro ok g hg
    unfold row
    rw [remove hg]
    exact Nat.cast_le.mpr ((h.2.1 g ((CutFailure.bit T g).mpr hg)).trans ok)

def sees (i : Fin 4) (x y z : ℕ) : Bool :=
  decide (cut i y ≤ val i x) && decide (cut i z ≤ val i x)

lemma seat (i : Fin 4) (P Q C : Bag 10) :
    Seat (row i) P Q C ↔ sees i (code P) (code Q) (code C) = true := by
  simp [Seat,safe,sees]



def good (x : ℕ) : Bool := Nat.testBit 0xfffffffffffffffefffffffffffffffefffffffffffffff0ffffffffffffe000fffffffffffffffefffffffffffffffefffefffefffefff0fffefffefffee000fffffffffffffffefffffffffffffffefffefffefffefff0fffefffefffee000fffffffffffffffefffffffefffefffefffefffefffefff0fffefffefffe8000 x
def paid (z : ℕ) : Bool := Nat.testBit 0x10000000100010111000000010001011f0117111f111f7fff00000000000000010001000100010117000100010001011f0117111f111fffff00000000000000010001000100010117000100010001011f0117111f111fffff00000000000000010001000100010117000101110111177f1117177f177fffff z

def verify (x y z : ℕ) : Bool :=
  (!(sees 0 x y z && sees 1 y x z && sees 2 z x y)) &&
  (!sees 0 x y z || good x) &&
  (!(cut 3 z ≤ val 3 x && cut 1 z ≤ val 1 y) || paid z) &&
  (!(good x && paid z && cut 0 y ≤ val 0 x && sees 1 y x z && sees 2 z x y))

lemma checked : sweep verify 10 0 0 0 = true := by decide +kernel

lemma bounds {H K Q : Bag 10} (d : Split H K Q) :
    ¬ (Seat (row 0) H K Q ∧ Seat (row 1) K H Q ∧ Seat (row 2) Q H K) ∧
    (Seat (row 0) H K Q → good (code H) = true) ∧
    (Safe (row 3) H Q → Safe (row 1) K Q → paid (code Q) = true) ∧
    (good (code H) = true → paid (code Q) = true → Safe (row 0) H K →
      Seat (row 1) K H Q → Seat (row 2) Q H K → False) := by
  have h := swept d verify checked
  simp only [seat,safe]
  simp [verify] at h
  grind

lemma forward {S : Bag 10} : is_alpha_eefx_bundle (row 0) 3 1 S → good (code S) = true := by
  rintro ⟨Y,dis,all,ok⟩
  have s : Split S (Y 0) (Y 1) := by
    intro g
    have hj (i) (h : g ∈ Y i) : g ∉ S := by
      have w := mem_biUnion.mpr ⟨i,mem_univ _,h⟩
      rw [all] at w
      exact (mem_sdiff.mp w).2
    refine ⟨?_,fun t h => hj _ h t,fun t h => hj _ h t,fun u => disjoint_left.mp (dis 0 1 (by decide)) u⟩
    by_cases h : g ∈ S
    · exact Or.inl h
    have w : g ∈ univ.biUnion Y := by rw [all]; simp [h]
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp w
    right
    fin_cases i <;> tauto
  simp only [one_mul] at ok
  exact (bounds s).2.1 ⟨ok 0,ok 1⟩

def Directed (a b c : Row 10) : Prop :=
  ∃ H K Q P C, Split H K Q ∧ Seat b K H Q ∧ Seat c Q H K ∧ Safe a H K ∧
    is_alpha_eefx_bundle a 3 1 H ∧ Split P C Q ∧ Safe a P Q ∧ Safe b C Q

lemma witness : Directed (row 0) (row 1) (row 2) := by
  let H : Bag 10 := {0,2,4}
  have h : code H = 21 := unique (by decide) (by decide +kernel)
  let K : Bag 10 := {1,7,9}
  have k : code K = 642 := unique (by decide) (by decide +kernel)
  let Q : Bag 10 := {3,5,6,8}
  have q : code Q = 360 := unique (by decide) (by decide +kernel)
  let S : Bag 10 := {6,7,8,9}
  have s : code S = 960 := unique (by decide) (by decide +kernel)
  let T : Bag 10 := {1,3,5}
  have t : code T = 42 := unique (by decide) (by decide +kernel)
  let P : Bag 10 := {0,4,9}
  have p : code P = 529 := unique (by decide) (by decide +kernel)
  let C : Bag 10 := {1,2,7}
  have c : code C = 134 := unique (by decide) (by decide +kernel)
  refine ⟨H,K,Q,P,C,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold Split
    decide +kernel
  · rw [seat,h,k,q]
    decide +kernel
  · rw [seat,h,k,q]
    decide +kernel
  · rw [safe,h,k]
    decide +kernel
  · apply EpistemicSupport.cert (K := S) (Q := T)
    · unfold Split
      decide +kernel
    rw [seat,h,s,t]
    decide +kernel
  · unfold Split
    decide +kernel
  · rw [safe,p,q]
    decide +kernel
  · rw [safe,c,q]
    decide +kernel

end IndependentPay
open EpistemicTriple IndependentPay

theorem epistemic_independent_payment_failure :
    ∃ a b c p : Row 10, is_monotone_valuation a ∧ is_monotone_valuation b ∧
      is_monotone_valuation c ∧ is_monotone_valuation p ∧ ¬ Exact a b c ∧ Directed a b c ∧
      ¬ ∃ H K Q P C, Split H K Q ∧ Seat b K H Q ∧ Seat c Q H K ∧ Safe a H K ∧
        is_alpha_eefx_bundle a 3 1 H ∧ Split P C Q ∧ Safe p P Q ∧ Safe b C Q := by
  refine ⟨row 0,row 1,row 2,row 3,mono 0,mono 1,mono 2,mono 3,?_,witness,?_⟩
  · rintro ⟨H,K,Q,d,h,k,q⟩
    exact (bounds d).1 ⟨h,k,q⟩
  rintro ⟨H,K,Q,P,C,d,k,q,h,f,s,u,v⟩
  exact (bounds d).2.2.2 (forward f) ((bounds s).2.2.1 u v) h k q
