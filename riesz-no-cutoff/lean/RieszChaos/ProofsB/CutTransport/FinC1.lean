module

public import RieszChaos.ProofsB.CutTransport.FinA3
public import RieszChaos.ProofsB.CutTransport.FinASD
public import RieszChaos.ProofsB.TwoLaw.M7ScoreM7ScoreInputBuild
public import RieszChaos.ProofsB.TwoLaw.M7ScorePairS11Pair
public import RieszChaos.ProofsB.S11Migrate.M7.M7FinalAdapters
public import RieszChaos.ProofsB.S11Migrate.M7.StepIdentity.IdnFinal

/-!
# FC part C1: the starred bound for every admissible symbol

`fic_star`: for a `CutTrial` `D`, a sampling pack `GPack` whose law agrees with `D.F`
for `N ≥ 1`, and `n ≥ 2` with the exponent condition, every symbol with `FiaSD` and
`GLT` satisfies `GStar D.F`. The two step identities are proved in `S11Migrate.M7.StepIdentity.IdnFinal`,
so no hypothesis about the tested step is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.FinC

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.S11Migrate.M7
open RieszChaos.ProofsB.CutAssembly
open RieszChaos.ProofsB.TwoLaw

/-- The exponent condition of the score input holds for every `n` large (the
coefficient of `n` is negative for every admissible row). -/
theorem fic_hexp_eventually (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ n : ℕ in atTop, predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100 := by
  have hb : -predictionA0 row + predictionKappa < 0 := by
    rcases hrow with rfl | rfl <;>
      norm_num [predictionA0, predictionKappa, scalesRowSubcritical, scalesRowCoulomb]
  set A := predictionA1 row + predictionKappa
  set B := -predictionA0 row + predictionKappa
  obtain ⟨M, hM⟩ := exists_nat_gt ((A + 101) / (-B))
  filter_upwards [eventually_ge_atTop (M + 1)] with n hn
  have hn' : (M : ℝ) ≤ (n : ℝ) - 1 := by
    have : ((M + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at this
    linarith
  have hnegB : 0 < -B := by linarith
  have h1 : (A + 101) / (-B) < (n : ℝ) - 1 := lt_of_lt_of_le hM hn'
  rw [div_lt_iff₀ hnegB] at h1
  nlinarith

/-- The starred bound depends on the law only through its values at `N ≥ 1`. -/
theorem fic_GStar_congr {lawN lawN' : ℕ → ℝ → Phase → ℝ}
    (h : ∀ N : ℕ, 1 ≤ N → lawN N = lawN' N)
    {symA : ℕ → ℝ → Phase → Pos} {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ}
    (hG : GStar lawN symA α T f χ row flow n) : GStar lawN' symA α T f χ row flow n := by
  intro η hη
  obtain ⟨C, hC, hev⟩ := hG η hη
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  intro s hs
  have e : m7sc_scoreGoodPartRow_gen lawN symA α T f χ row flow n s N =
      m7sc_scoreGoodPartRow_gen lawN' symA α T f χ row flow n s N := by
    unfold m7sc_scoreGoodPartRow_gen
    rw [h N hN1]
  rw [← e]
  exact hN s hs

/-- The starred bound for every symbol with `FiaSD` and `GLT`, for the law `D.F`. -/
theorem fic_star (D : CutTrial) {n : ℕ} (hn : 2 ≤ n)
    (hexp : predictionA1 D.row + predictionKappa +
      (-predictionA0 D.row + predictionKappa) * ((n : ℝ) - 1) < -100)
    {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    (hP : GPack D.α D.T D.g lawN lawD) (hlaw : ∀ N : ℕ, 1 ≤ N → lawN N = D.F N) :
    ∀ symA : ℕ → ℝ → Phase → Pos, RieszChaos.ProofsB.FinA.FiaSD D symA →
      GLT symA D.α D.T D.g D.χ D.row D.flow n →
        GStar D.F symA D.α D.T D.g D.χ D.row D.flow n := by
  intro symA hSD hLT
  have hα := D.hα
  have hd := D.hd
  have hχ := D.hχ
  have hrow := D.hrow
  -- the FA integrability fields, transferred from `D.F` to `lawN` (equal for `N ≥ 1`)
  have hI : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N),
        Integrable (fun Z : Config N =>
          (1 - transEta D.χ D.row N u * switchCij D.χ D.row N i j Z) *
            |RieszChaos.ProofsB.cut_LT D.flow (symA N) D.χ D.row n s i j u Z|)
          (productLaw (lawN N) s N) := by
    filter_upwards [RieszChaos.ProofsB.FinA.fia_integrable_LT D symA hSD n,
      eventually_ge_atTop 1] with N hN hN1
    rw [hlaw N hN1]
    exact hN
  have hII : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            (1 - transEta D.χ D.row N u * switchCij D.χ D.row N i j Z) *
              |RieszChaos.ProofsB.cut_LT D.flow (symA N) D.χ D.row n s i j u Z|
            ∂(productLaw (lawN N) s N)) volume 0 (signH D.row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
              ((1 - transEta D.χ D.row N u * switchCij D.χ D.row N i j Z) *
                |RieszChaos.ProofsB.cut_LT D.flow (symA N) D.χ D.row n s i j u Z|)
            ∂(productLaw (lawN N) s N)) volume 0 (signH D.row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            (1 - goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z) *
              ((1 - transEta D.χ D.row N u * switchCij D.χ D.row N i j Z) *
                |RieszChaos.ProofsB.cut_LT D.flow (symA N) D.χ D.row n s i j u Z|)
            ∂(productLaw (lawN N) s N)) volume 0 (signH D.row N) := by
    filter_upwards [RieszChaos.ProofsB.FinA.fia_intervalIntegrable_LT D symA hSD n,
      eventually_ge_atTop 1] with N hN hN1
    rw [hlaw N hN1]
    intro s hs i j hij
    obtain ⟨hgood, hbad, htot⟩ := hN s hs i j hij
    exact ⟨htot, hgood, hbad⟩
  have hsteps := m7Steps_uniform_of_clamped_identities_final
    (f := D.g) (χ := D.χ) (row := D.row) hα (hP.toGPath.toSgcPath) hχ hrow hd
    (idn_background_step_identity hα hP.toGPath.toSgcPath hχ hrow hd)
    (idn_tested_step_identity hα hP.toGPath.toSgcPath hχ hrow hd)
  have hK0 : 0 ≤ m7StepK D.α D.row D.χ D.hχ := m7StepK_nonneg hα D.row D.χ D.hχ
  have hIn := m7sc_m7ScoreInput_of_bii_gen hα hP hχ hrow hd hn hexp D.clamped hK0
    (hsteps.1 n hn D.flow D.clamped) (hsteps.2 n hn D.flow D.clamped) hI hII
  obtain ⟨hIn'⟩ := hIn
  have hGlaw := m7sc_transcostGoodPart_starbound_gen hP D.frame hχ hrow hα hd
    (m7InitC_nonneg_gen hP.toGPath) hIn' hLT
  exact fic_GStar_congr hlaw hGlaw

end RieszChaos.ProofsB.FinC
