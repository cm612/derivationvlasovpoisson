module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.WeightedAux
public import RieszChaos.ProofsB.TwoLaw.M7RowFibreS11WeightedBounds02
public import RieszChaos.ProofsB.TwoLaw.M7RowFibreS11WeightedWeightedLintegral

/-! Version for two laws of
`RieszChaos.ProofsB.M7RowFibre.S11.Weighted.WeightedAux`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7

lemma m7rf_lintegral_fiberGoodK_mul_kernel_eq_gen {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {ζ : Pos}
    (hN : 1 ≤ N) (hu : 0 ≤ u)
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z) :
    (∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodK α χ row flow n s N i j u Z z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
        ∂(oneParticleMeasure (lawD s))) =
      ENNReal.ofReal u *
        (∫⁻ z : Phase, ENNReal.ofReal
            (m7rf_fiberGoodSingle 3 α χ row flow n s N i j u Z z) *
          ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
          ∂(oneParticleMeasure (lawD s))) +
        (∫⁻ z : Phase, ENNReal.ofReal
            (m7rf_fiberGoodSingle 2 α χ row flow n s N i j u Z z) *
          ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
          ∂(oneParticleMeasure (lawD s))) := by
  classical
  have hposmeas : Measurable (fun z : Phase => position z - ζ) :=
    measurable_fst.sub measurable_const
  have hKmeas : Measurable (fun z : Phase =>
      ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖) :=
    ENNReal.measurable_ofReal.comp
      (((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hposmeas).norm)
  have hmeas3 : Measurable (fun z : Phase =>
      ENNReal.ofReal (m7rf_fiberGoodSingle 3 α χ row flow n s N i j u Z z)) :=
    ENNReal.measurable_ofReal.comp
      (m7rf_measurable_fiberGoodSingle 3 α χ row flow n s N i j u Z hS5 hN)
  have hmeas2 : Measurable (fun z : Phase =>
      ENNReal.ofReal (m7rf_fiberGoodSingle 2 α χ row flow n s N i j u Z z)) :=
    ENNReal.measurable_ofReal.comp
      (m7rf_measurable_fiberGoodSingle 2 α χ row flow n s N i j u Z hS5 hN)
  have hpt : ∀ z : Phase,
      ENNReal.ofReal (m7rf_fiberGoodK α χ row flow n s N i j u Z z) *
          ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖ =
        ENNReal.ofReal u *
            (ENNReal.ofReal (m7rf_fiberGoodSingle 3 α χ row flow n s N i j u Z z) *
              ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖) +
          (ENNReal.ofReal (m7rf_fiberGoodSingle 2 α χ row flow n s N i j u Z z) *
            ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖) := by
    intro z
    have h3nn : 0 ≤ m7rf_fiberGoodSingle 3 α χ row flow n s N i j u Z z :=
      m7rf_fiberGoodSingle_nonneg 3 α χ row flow n s N i j u Z z hN
    have h2nn : 0 ≤ m7rf_fiberGoodSingle 2 α χ row flow n s N i j u Z z :=
      m7rf_fiberGoodSingle_nonneg 2 α χ row flow n s N i j u Z z hN
    rw [m7rf_fiberGoodK_eq_combination]
    rw [ENNReal.ofReal_add (mul_nonneg hu h3nn) h2nn]
    rw [ENNReal.ofReal_mul hu]
    ring
  calc (∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodK α χ row flow n s N i j u Z z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
        ∂(oneParticleMeasure (lawD s)))
      = ∫⁻ z : Phase,
          (ENNReal.ofReal u *
              (ENNReal.ofReal (m7rf_fiberGoodSingle 3 α χ row flow n s N i j u Z z) *
                ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖) +
            (ENNReal.ofReal (m7rf_fiberGoodSingle 2 α χ row flow n s N i j u Z z) *
              ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖))
          ∂(oneParticleMeasure (lawD s)) := by
        apply lintegral_congr; intro z; exact hpt z
    _ = (∫⁻ z : Phase,
          ENNReal.ofReal u *
            (ENNReal.ofReal (m7rf_fiberGoodSingle 3 α χ row flow n s N i j u Z z) *
              ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖)
          ∂(oneParticleMeasure (lawD s))) +
        (∫⁻ z : Phase,
          ENNReal.ofReal (m7rf_fiberGoodSingle 2 α χ row flow n s N i j u Z z) *
            ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
          ∂(oneParticleMeasure (lawD s))) := by
        exact lintegral_add_right _ (hmeas2.mul hKmeas)
    _ = ENNReal.ofReal u *
          (∫⁻ z : Phase, ENNReal.ofReal
              (m7rf_fiberGoodSingle 3 α χ row flow n s N i j u Z z) *
            ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
            ∂(oneParticleMeasure (lawD s))) +
        (∫⁻ z : Phase,
          ENNReal.ofReal (m7rf_fiberGoodSingle 2 α χ row flow n s N i j u Z z) *
            ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
          ∂(oneParticleMeasure (lawD s))) := by
        congr 1
        exact lintegral_const_mul' (ENNReal.ofReal u)
          (fun z : Phase => ENNReal.ofReal
              (m7rf_fiberGoodSingle 3 α χ row flow n s N i j u Z z) *
            ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖)
          (by simp : ENNReal.ofReal u ≠ ⊤)

lemma m7rf_lintegral_fiberGoodSingle_kernel_le_ofReal_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ} (Z : Config N)
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z)
    {l : ℝ} (hl : (row.d : ℝ) < l) (ζ : Pos)
    (hα0 : 0 < α) (hαβ : α ≤ 2 - (row.d : ℝ)) (hd0 : 0 ≤ (row.d : ℝ))
    (hd1 : (row.d : ℝ) < 1 / 2) (hu : 0 < u) (hu1 : u < 1)
    (hR1 : 2 * signRstar row N < 1)
    {Ctp : ℝ} (hCtp_nn : 0 ≤ Ctp)
    (hCtp : ∀ {r c : ℝ}, 0 ≤ r → 0 ≤ c →
      oneParticleMeasure (lawD s)
        {z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z ∧
          fiberRel α χ row flow n s N i j u Z z ≤ r ∧
          ‖position z - ζ‖ ≤ c} ≤
        ENNReal.ofReal (Ctp * min (r ^ 3) (min (c ^ 3) (r ^ 3 * c ^ 3 / u ^ 3)))) :
    (∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
        ∂(oneParticleMeasure (lawD s))) ≤
      ENNReal.ofReal
        ((∫ z : Phase, m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z
            ∂(oneParticleMeasure (lawD s))) +
          Ctp * ∑' m : ℕ,
            ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
                (-(l - (row.d : ℝ))) *
              (∑' q : ℕ, spatialSummand (row.d : ℝ)
                ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q))) := by
  classical
  have h := m7rf_lintegral_fiberGoodSingle_kernel_le_gen (hf := hf) (row := row)
    (flow := flow) (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j)
    hN hs (u := u) (Z := Z) hS5 hl ζ hα0 hαβ hd0 hd1 hu hu1 hR1 hCtp_nn hCtp
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  have hLpos : 0 < 2 * signRstar row N := by positivity
  have hβ0 : 0 < l - (row.d : ℝ) := by linarith
  have hsumm := summable_weighted_double_sum (d := (row.d : ℝ)) (a := signA row N)
    (L := 2 * signRstar row N) (u := u) (β := l - (row.d : ℝ))
    hd0 hd1 (signA_pos row hN) hLpos hR1 hu hu1 hβ0
  have hrv_nn : ∀ m : ℕ, 0 ≤ (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
      (-(l - (row.d : ℝ))) := by
    intro m
    refine Real.rpow_nonneg ?_ _
    have hp : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_nonneg (by norm_num) _
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * signRstar row N) hp
    linarith [signA_pos row hN]
  have hW_nn : ∀ m : ℕ, 0 ≤ ∑' q : ℕ, spatialSummand (row.d : ℝ)
      ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q := by
    intro m
    apply tsum_nonneg
    intro q
    have hr : 0 < (2 * signRstar row N) * (1 / 2 : ℝ) ^ m := by positivity
    exact spatialSummand_nonneg hr.le hu q
  have hterm_nn : ∀ m : ℕ, 0 ≤
      ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
          (-(l - (row.d : ℝ)))) *
        (∑' q : ℕ, spatialSummand (row.d : ℝ)
          ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q) :=
    fun m => mul_nonneg (hrv_nn m) (hW_nn m)
  have hreal_eq : (∑' m : ℕ, ENNReal.ofReal
        (((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
            (-(l - (row.d : ℝ)))) *
          (∑' q : ℕ, spatialSummand (row.d : ℝ)
            ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q))) =
      ENNReal.ofReal (∑' m : ℕ,
        ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
            (-(l - (row.d : ℝ)))) *
          (∑' q : ℕ, spatialSummand (row.d : ℝ)
            ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q)) :=
    (ENNReal.ofReal_tsum_of_nonneg hterm_nn hsumm).symm
  have hb := m7rf_integrable_fiberGoodSingle_gen l α χ row flow n s N i j u Z hf hN hs hS5 hl
  have hnn_ae : 0 ≤ᵐ[oneParticleMeasure (lawD s)]
      m7rf_fiberGoodSingle l α χ row flow n s N i j u Z :=
    Filter.Eventually.of_forall fun z =>
      m7rf_fiberGoodSingle_nonneg l α χ row flow n s N i j u Z z hN
  have hof : ENNReal.ofReal (∫ z : Phase,
        m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (lawD s))) =
      ∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z)
        ∂(oneParticleMeasure (lawD s)) :=
    ofReal_integral_eq_lintegral_ofReal hb hnn_ae
  have hI_nn : 0 ≤ ∫ z : Phase, m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z
      ∂(oneParticleMeasure (lawD s)) :=
    integral_nonneg fun z => m7rf_fiberGoodSingle_nonneg l α χ row flow n s N i j u Z z hN
  have hD_nn : 0 ≤ ∑' m : ℕ,
      ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
          (-(l - (row.d : ℝ)))) *
        (∑' q : ℕ, spatialSummand (row.d : ℝ)
          ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q) :=
    tsum_nonneg hterm_nn
  have hRHS_eq : (∫⁻ z : Phase,
        ENNReal.ofReal (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z)
        ∂(oneParticleMeasure (lawD s))) +
      ENNReal.ofReal Ctp * ∑' m : ℕ, ENNReal.ofReal
        (((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
            (-(l - (row.d : ℝ)))) *
          (∑' q : ℕ, spatialSummand (row.d : ℝ)
            ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q)) =
      ENNReal.ofReal
        ((∫ z : Phase, m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z
            ∂(oneParticleMeasure (lawD s))) +
          Ctp * ∑' m : ℕ,
            ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
                (-(l - (row.d : ℝ))) *
              (∑' q : ℕ, spatialSummand (row.d : ℝ)
                ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q))) := by
    rw [← hof, hreal_eq, ← ENNReal.ofReal_mul hCtp_nn,
      ← ENNReal.ofReal_add hI_nn (mul_nonneg hCtp_nn hD_nn)]
  refine h.trans ?_
  rw [hRHS_eq]

end RieszChaos.ProofsB.S11
