module

public import RieszChaos.ProofsB.CutTransport.FinB0
public import RieszChaos.ProofsB.CutBIII.TrialCrudeMain
public import RieszChaos.ProofsB.CutBIII.SymbolGrowth
public import RieszChaos.ProofsB.CutBIII.Mix
public import RieszChaos.ProofsB.CutBIII.Moment
public import RieszChaos.ProofsB.CutBIII.MomentCrude
public import RieszChaos.ProofsB.CutBIII.MomentWeight
public import RieszChaos.ProofsB.CutBIII.BadHolder

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.GfsSplit

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.CutAssembly
open RieszChaos.ProofsB.CutBIII

/-! ## Part FB, step B1: the inner integral over a set and the Hölder bound -/

/-- Inner bound: the switched `cut_LT` integrand over a measurable set `E` is bounded by
the crude majorant integrated over `E`. -/
lemma fib_inner_le (D : CutTrial) (n : ℕ) (exp : ℕ) {N : ℕ} (hN : 1 ≤ N) (s : ℝ)
    (i j : Fin N) {u : ℝ} (hu0 : 0 < u) (E : Set (Config N)) (hE : MeasurableSet E)
    {C0 K : ℝ} (hC0 : 0 ≤ C0)
    (hCrude : ∀ Z : Config N,
      |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z| ≤
        C0 * (N : ℝ) ^ K * cutCrudeWeight exp Z * crudeH D.α Z)
    (hInt : Integrable (fun Z : Config N => cutCrudeWeight exp Z * crudeH D.α Z)
      (productLaw (D.F N) s N)) :
    ∫ Z : Config N, E.indicator (fun Z : Config N =>
        (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
          |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|) Z ∂(productLaw (D.F N) s N) ≤
      C0 * (N : ℝ) ^ K * ∫ Z in E, cutCrudeWeight exp Z * crudeH D.α Z
        ∂(productLaw (D.F N) s N) := by
  have hc0 : 0 ≤ C0 * (N : ℝ) ^ K := mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hW0 : ∀ Z : Config N, 0 ≤ cutCrudeWeight exp Z * crudeH D.α Z := fun Z =>
    mul_nonneg (cutCrudeWeight_nonneg exp Z) (crudeH_nonneg D.α Z)
  have hpt : ∀ Z : Config N,
      E.indicator (fun Z : Config N =>
        (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
          |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|) Z ≤
      E.indicator (fun Z : Config N => (C0 * (N : ℝ) ^ K) *
        (cutCrudeWeight exp Z * crudeH D.α Z)) Z := by
    intro Z
    by_cases hZ : Z ∈ E
    · rw [Set.indicator_of_mem hZ, Set.indicator_of_mem hZ]
      have hcut := oneMinus_cut_mem_Icc (χ := D.χ) D.hχ D.row hN hu0.le i j Z
      have hL := hCrude Z
      have hLnn : 0 ≤ |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z| := abs_nonneg _
      calc (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
            |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|
          ≤ 1 * |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z| :=
            mul_le_mul_of_nonneg_right hcut.2 hLnn
        _ = |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z| := one_mul _
        _ ≤ C0 * (N : ℝ) ^ K * cutCrudeWeight exp Z * crudeH D.α Z := hL
        _ = (C0 * (N : ℝ) ^ K) * (cutCrudeWeight exp Z * crudeH D.α Z) := by ring
    · rw [Set.indicator_of_notMem hZ, Set.indicator_of_notMem hZ]
  have hmaj : Integrable (E.indicator (fun Z : Config N => (C0 * (N : ℝ) ^ K) *
      (cutCrudeWeight exp Z * crudeH D.α Z))) (productLaw (D.F N) s N) :=
    (hInt.const_mul (C0 * (N : ℝ) ^ K)).indicator hE
  have hmaj_nn : ∀ Z : Config N, 0 ≤ E.indicator (fun Z : Config N => (C0 * (N : ℝ) ^ K) *
      (cutCrudeWeight exp Z * crudeH D.α Z)) Z := fun Z =>
    Set.indicator_nonneg (fun Z _ => mul_nonneg hc0 (hW0 Z)) Z
  have hle := RieszChaos.ProofsB.CutBIII.integral_le_of_pointwise_le_of_nonneg hpt hmaj_nn hmaj
  refine hle.trans (le_of_eq ?_)
  rw [integral_indicator hE, integral_const_mul]

/-- Moment constants and the Hölder bound on a set of small probability: there are
`Cb` and an exponent `Dx` such that for every measurable `B` of probability at most
`N^(-Dx)`, the crude weight integral over `B` is at most `Cb N^(-(3+K))`. -/
lemma fib_Ibad (T α : ℝ) (F : ℕ → ℝ → Phase → ℝ) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (exp : ℕ) (hDecay : RieszChaos.ProofsB.CutBIII.CutLawDecay T F) (K : ℝ) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∃ Dx : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ B : Set (Config N), MeasurableSet B →
        (productLaw (F N) s N).real B ≤ (N : ℝ) ^ (-Dx) →
        Integrable (fun Z : Config N => cutCrudeWeight exp Z * crudeH α Z)
          (productLaw (F N) s N) ∧
        ∫ Z in B, cutCrudeWeight exp Z * crudeH α Z ∂(productLaw (F N) s N) ≤
          Cb * (N : ℝ) ^ (-(3 + K)) := by
  obtain ⟨M0, P0, hM0, hMomEv⟩ := cut_crudeH_rpow43_le_of_decay hDecay hα hα2
  obtain ⟨Mw, hMw0, hWmomEv⟩ := cut_crudeWeight_eight_lintegral_le_of_decay hDecay exp
  refine ⟨Mw ^ (1 / 8 : ℝ) * M0 ^ (3 / 4 : ℝ), by
    have h1 : 0 ≤ Mw ^ (1 / 8 : ℝ) := Real.rpow_nonneg hMw0 _
    have h2 : 0 ≤ M0 ^ (3 / 4 : ℝ) := Real.rpow_nonneg hM0 _
    positivity, 8 * (K + 3 * P0 / 4 + 4), ?_⟩
  intro N hN1 s hs B hB hBprob
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN1)
  haveI : IsProbabilityMeasure (productLaw (F N) s N) := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => vlasovMeasure (F N) s)
    haveI := hDecay.probability N hN1 s hs
    infer_instance
  obtain ⟨hL43, _⟩ := hMomEv s hs N hN1
  have hP8 := hWmomEv N hN1 s hs
  let Pw : Config N → ℝ := fun Z => cutCrudeWeight exp Z
  let Hh : Config N → ℝ := fun Z => crudeH α Z
  let μ := productLaw (F N) s N
  have hCp0 : 0 ≤ Mw * (N : ℝ) ^ 8 := mul_nonneg hMw0 (pow_nonneg hNpos.le 8)
  have hCH0 : 0 ≤ M0 * (N : ℝ) ^ P0 := mul_nonneg hM0 (Real.rpow_nonneg hNpos.le _)
  have hMp0 : 0 ≤ (N : ℝ) ^ (-(8 * (K + 3 * P0 / 4 + 4))) := Real.rpow_nonneg hNpos.le _
  have hP8' : ∫⁻ Z : Config N, ENNReal.ofReal (Pw Z ^ 8) ∂μ ≤
      ENNReal.ofReal (Mw * (N : ℝ) ^ 8) := by
    simpa [μ, Pw] using hP8
  have hL43' : ∫⁻ Z : Config N, ENNReal.ofReal (Hh Z ^ (4 / 3 : ℝ)) ∂μ ≤
      ENNReal.ofReal (M0 * (N : ℝ) ^ P0) := by
    simpa [μ, Hh] using hL43
  have hH := cut_weighted_crudeH_integrable_and_bound
    (μ := μ) (P := Pw) (H := Hh) (measurable_cutCrudeWeight exp) measurable_crudeH
    (cutCrudeWeight_nonneg exp) (crudeH_nonneg α) hCp0 hCH0 hP8' hL43' hB
    (Real.rpow_nonneg hNpos.le _) hBprob
  refine ⟨hH.1, ?_⟩
  have h' := hH.2
  have hcp : (Mw * (N : ℝ) ^ 8) ^ (1 / 8 : ℝ) = Mw ^ (1 / 8 : ℝ) * (N : ℝ) := by
    rw [Real.mul_rpow hMw0 (pow_nonneg hNpos.le 8)]
    congr 1
    rw [show (N : ℝ) ^ 8 = (N : ℝ) ^ (((8 : ℕ) : ℝ)) by rw [Real.rpow_natCast]]
    rw [← Real.rpow_mul hNpos.le,
      show (((8 : ℕ) : ℝ) * (1 / 8 : ℝ)) = 1 by norm_num, Real.rpow_one]
  have hch : (M0 * (N : ℝ) ^ P0) ^ (3 / 4 : ℝ) = M0 ^ (3 / 4 : ℝ) * (N : ℝ) ^ (P0 * (3 / 4)) := by
    rw [Real.mul_rpow hM0 (Real.rpow_nonneg hNpos.le _), Real.rpow_mul hNpos.le]
  have hmp : ((N : ℝ) ^ (-(8 * (K + 3 * P0 / 4 + 4)))) ^ (1 / 8 : ℝ) =
      (N : ℝ) ^ ((-(8 * (K + 3 * P0 / 4 + 4))) * (1 / 8 : ℝ)) :=
    (Real.rpow_mul hNpos.le _ _).symm
  rw [hcp, hch, hmp] at h'
  have hcomb : (N : ℝ) * (N : ℝ) ^ (P0 * (3 / 4)) * (N : ℝ) ^ ((-(8 * (K + 3 * P0 / 4 + 4))) * (1 / 8 : ℝ))
      = (N : ℝ) ^ (-(3 + K)) := by
    rw [show (-(3 + K) : ℝ) = (1 + P0 * (3 / 4)) + (-(8 * (K + 3 * P0 / 4 + 4))) * (1 / 8 : ℝ) by ring,
      Real.rpow_add hNpos, Real.rpow_add hNpos, Real.rpow_one]
  refine h'.trans_eq ?_
  calc Mw ^ (1 / 8 : ℝ) * (N : ℝ) * (M0 ^ (3 / 4 : ℝ) * (N : ℝ) ^ (P0 * (3 / 4))) *
        (N : ℝ) ^ ((-(8 * (K + 3 * P0 / 4 + 4))) * (1 / 8 : ℝ))
      = Mw ^ (1 / 8 : ℝ) * M0 ^ (3 / 4 : ℝ) *
          ((N : ℝ) * (N : ℝ) ^ (P0 * (3 / 4)) * (N : ℝ) ^ ((-(8 * (K + 3 * P0 / 4 + 4))) * (1 / 8 : ℝ))) := by
        ring
    _ = Mw ^ (1 / 8 : ℝ) * M0 ^ (3 / 4 : ℝ) * (N : ℝ) ^ (-(3 + K)) := by rw [hcomb]

end RieszChaos.ProofsB.GfsSplit
