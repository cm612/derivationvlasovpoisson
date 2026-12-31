module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.TwoLaw.TwoLawAuxC
public import RieszChaos.ProofsB.M6Uniform.M6FiberNoIJUniform
public import RieszChaos.ProofsB.TwoLaw.M6UniformM6KernelUniform
public import RieszChaos.ProofsB.TwoLaw.S10R1R1Engine
public import RieszChaos.ProofsB.TwoLaw.S11M2M2CoordReg
public import RieszChaos.ProofsB.TwoLaw.S11M2M2CoordRegCore
public import RieszChaos.ProofsB.TwoLaw.S11M2M2Fiber
public import RieszChaos.ProofsB.TwoLaw.S3GoodMeasure

/-! Version for two laws of
`RieszChaos.ProofsB.M6Uniform.M6FiberNoIJUniform`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11M6

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.S11.M2

theorem m6_integral_weighted_noIJ_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {C0 : ℝ}
    (hbase : GPack α T f lawN lawD)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hC0 : 0 ≤ C0) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        (∫ Z : Config N,
          ∑ k ∈ predictionIndexSet i j,
            RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
              m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k
          ∂(productLaw (lawN N) s N)) ≤
        C * (N : ℝ) ^ η * (signH row N) ^ 2 *
          (∫ Z : Config N,
            predictionRowMean (predictionIndexSet i j)
              (fun k => m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k)
            ∂(productLaw (lawN N) s N)) := by
  intro η hη
  obtain ⟨C, hC0', hev⟩ := m6_first_kernel_le_gen hbase hframe hχ hrow hα hd η hη
  refine ⟨C, hC0', ?_⟩
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with N hfirst hN
  intro s hs i j hij
  have hμprob : IsProbabilityMeasure (oneParticleMeasure ((lawN N) s)) :=
    isProbabilityMeasure_oneParticleMeasure_of_base_gen hbase hframe hs
  have hprob : IsProbabilityMeasure (productLaw (lawN N) s N) := by
    haveI : IsProbabilityMeasure (vlasovMeasure (lawN N) s) := by
      simpa [vlasovMeasure, oneParticleMeasure] using hμprob
    rw [productLaw_eq_pi_gen (lawN := lawN)]; infer_instance
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  set I := predictionIndexSet i j
  let g : Fin N → Config N → ℝ := fun k Z =>
    m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k
  let F : Fin N → Config N → ℝ := fun k Z =>
    RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z * g k Z
  let B : ℝ := C * (N : ℝ) ^ η * (signH row N) ^ 2 / (N : ℝ)
  have hB0 : 0 ≤ B := by
    have hh2 : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
    have hNη0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le _
    dsimp [B]
    positivity
  have hg_meas : ∀ k, Measurable (g k) := fun k =>
    m2VerrNoIJ_measurable_gen hbase.toGPath hχ hrow hN hs i j C0 k
  have hg_ind : ∀ k, k ∈ I → ∀ W z, g k (Function.update W i z) = g k W := by
    intro k hk W z
    exact m2VerrNoIJ_update_i (C0 := C0) hij W z k hk
  have hg_nn : ∀ k, k ∈ I → ∀ Z, 0 ≤ g k Z := by
    intro k hk Z
    exact m2VerrNoIJ_nonneg hrow hN hC0 hk
  have hg_int : ∀ k, k ∈ I → Integrable (g k) (productLaw (lawN N) s N) := by
    intro k hk
    exact m2VerrNoIJ_integrable_gen (n := n) hbase hframe hχ hrow hα
      (by
        have hd0 : 0 ≤ (row.d : ℝ) := by
          rcases hrow with rfl | rfl <;>
            norm_num [scalesRowSubcritical, scalesRowCoulomb]
        linarith) hs hN i j C0 hij k hk
  
  have hterm : ∀ k ∈ I,
      Integrable (F k) (productLaw (lawN N) s N) ∧
      (∫ Z : Config N, F k Z ∂(productLaw (lawN N) s N)) ≤
        B * (∫ Z : Config N, g k Z ∂(productLaw (lawN N) s N)) := by
    intro k hk
    have hki : k ≠ i := (mem_predictionIndexSet.mp hk).1
    let κ : Config N → Phase → ℝ := fun W z => F k (Function.update W i z)
    have hF_meas : Measurable (F k) := by
      have hJmeas : Measurable (fun Z : Config N =>
          RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z) := by
        have := measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) i k
        simpa [predictionJMatrix] using this
      exact hJmeas.mul (hg_meas k)
    have hF_nn : ∀ Z, 0 ≤ F k Z := by
      intro Z
      have hJnn := RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl)
        flow.Φ s i k Z
      exact mul_nonneg hJnn (hg_nn k hk Z)
    have hκ_nn : ∀ W z, 0 ≤ κ W z := fun W z => hF_nn _
    
    have hκ_eq : ∀ W z, κ W z =
        ((1 / (N : ℝ)) * predictionJKernel row N (signB row N) flow.Φ s z (W k)) *
          g k W := by
      intro W z
      dsimp [κ, F]
      rw [m2_predictionJ_update_self row (signB row N) flow.Φ s W i k z hki,
        hg_ind k hk W z]
    have hkernel_meas : ∀ W : Config N, Measurable (fun z : Phase =>
        predictionJKernel row N (signB row N) flow.Φ s z (W k)) := by
      intro W
      have hmeas_pair :=
        RieszChaos.ProofsB.S10.R1.measurable_predictionJKernel_phasepair_of_signRow
          flow s hrow hN (signB_pos' row hN)
      have hpair : Measurable (fun z : Phase => (z, W k)) :=
        measurable_id.prodMk (measurable_const : Measurable fun _ : Phase => W k)
      have hcomp := hmeas_pair.comp hpair
      simpa [Function.comp_def] using hcomp
    have hκ_int : ∀ W, Integrable (κ W) (oneParticleMeasure ((lawN N) s)) := by
      intro W
      have hmeas : Measurable (κ W) := by
        have h1 : Measurable (fun z : Phase =>
            ((1 / (N : ℝ)) * g k W) *
              predictionJKernel row N (signB row N) flow.Φ s z (W k)) :=
          (hkernel_meas W).const_mul _
        have heq : (fun z : Phase => κ W z) =
            fun z : Phase => ((1 / (N : ℝ)) * g k W) *
              predictionJKernel row N (signB row N) flow.Φ s z (W k) := by
          funext z
          rw [hκ_eq W z]
          ring
        change Measurable (fun z : Phase => κ W z)
        rw [heq]
        exact h1
      refine Integrable.of_bound hmeas.aestronglyMeasurable
        ((1 / (N : ℝ)) * (130 * (N : ℝ) ^ 2) * |g k W|) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs]
      have hnn : 0 ≤ κ W z := hκ_nn W z
      rw [abs_of_nonneg hnn, hκ_eq W z]
      have hKnn := RieszChaos.ProofsB.S10.R1.predictionJKernel_nonneg_of_signRow
        hrow hN (Or.inl rfl) flow.Φ s z (W k)
      have hKle := RieszChaos.ProofsB.S10.R1.predictionJKernel_le_poly_gen
        hframe hrow hN (Or.inl rfl) hs z (W k)
      have hfac : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      calc ((1 / (N : ℝ)) * predictionJKernel row N (signB row N) flow.Φ s z (W k)) *
            g k W
          = (predictionJKernel row N (signB row N) flow.Φ s z (W k) *
              (1 / (N : ℝ))) * g k W := by ring
        _ ≤ ((130 * (N : ℝ) ^ 2) * (1 / (N : ℝ))) * |g k W| := by
            refine mul_le_mul ?_ ?_ ?_ ?_
            · exact mul_le_mul_of_nonneg_right hKle hfac
            · exact le_abs_self _
            · exact hg_nn k hk W
            · positivity
        _ = (1 / (N : ℝ)) * (130 * (N : ℝ) ^ 2) * |g k W| := by ring
    have hκ_bound : ∀ W, (∫ z : Phase, κ W z ∂(oneParticleMeasure ((lawN N) s))) ≤
        B * g k W := by
      intro W
      have hInt : Integrable (κ W) (oneParticleMeasure ((lawN N) s)) := hκ_int W
      have hEqfun : (fun z : Phase => κ W z) =
          fun z => (((1 / (N : ℝ)) * g k W) *
            predictionJKernel row N (signB row N) flow.Φ s z (W k)) := by
        funext z
        rw [hκ_eq W z]
        ring
      rw [hEqfun, integral_const_mul]
      have hcommInt : (∫ z : Phase,
          predictionJKernel row N (signB row N) flow.Φ s z (W k)
            ∂(oneParticleMeasure ((lawN N) s))) =
          ∫ z : Phase, predictionJKernel row N (signB row N) flow.Φ s (W k) z
            ∂(oneParticleMeasure ((lawN N) s)) := by
        apply integral_congr_ae
        filter_upwards with z
        exact m2_predictionJKernel_comm row N (signB row N) flow.Φ s z (W k)
      rw [hcommInt]
      have hbound := hfirst s hs (signB row N) (Or.inl rfl) (W k)
      have hfac_nn : 0 ≤ (1 / (N : ℝ)) * g k W :=
        mul_nonneg (by positivity) (hg_nn k hk W)
      have hgm : Measurable (fun z : Phase =>
          predictionJKernel row N (signB row N) flow.Φ s (W k) z) := by
        have hmp := RieszChaos.ProofsB.S10.R1.measurable_predictionJKernel_phasepair_of_signRow
          flow s hrow hN (signB_pos' row hN)
        have hpair : Measurable (fun z : Phase => (W k, z)) :=
          (measurable_const : Measurable fun _ : Phase => W k).prodMk measurable_id
        have hcomp := hmp.comp hpair
        simpa [Function.comp_def] using hcomp
      have hg0 : ∀ z : Phase, 0 ≤ predictionJKernel row N (signB row N) flow.Φ s (W k) z :=
        fun z => RieszChaos.ProofsB.S10.R1.predictionJKernel_nonneg_of_signRow hrow hN (Or.inl rfl) flow.Φ s (W k) z
      have hgM : ∀ z : Phase, predictionJKernel row N (signB row N) flow.Φ s (W k) z
          ≤ 130 * (N : ℝ) ^ 2 :=
        fun z => RieszChaos.ProofsB.S10.R1.predictionJKernel_le_poly_gen hframe hrow hN (Or.inl rfl) hs (W k) z
      have hbound' := gaC_integral_lawN_le_bdd (N := N) hbase (profileTimeInterval_subset hs) hgm hg0 hgM hbound
      calc ((1 / (N : ℝ)) * g k W) *
            (∫ z : Phase, predictionJKernel row N (signB row N) flow.Φ s (W k) z
              ∂(oneParticleMeasure ((lawN N) s)))
          ≤ ((1 / (N : ℝ)) * g k W) * (C * (N : ℝ) ^ η * (signH row N) ^ 2) :=
            mul_le_mul_of_nonneg_left hbound' hfac_nn
        _ = B * g k W := by dsimp [B]; field_simp [hNne]
    have hmain := fiber_bound_mul_gen (lawN := lawN) (i := i) hμprob
      (g := fun _ => (1 : ℝ)) (F := F k) (κ := κ)
      (h := fun Z => g k Z) (B := B)
      hB0 measurable_const
      (fun W z => rfl) (fun Z => zero_le_one)
      (hg_meas k) (hg_ind k hk) (hg_nn k hk)
      (by simpa using hg_int k hk)
      hF_meas hF_nn
      (fun W z => by dsimp [κ]; rw [mul_one])
      hκ_nn hκ_int hκ_bound
    refine ⟨hmain.1, ?_⟩
    have := hmain.2
    simpa [mul_one] using this
  
  have hFint : ∀ k ∈ I, Integrable (F k) (productLaw (lawN N) s N) :=
    fun k hk => (hterm k hk).1
  rw [integral_finsetSum I hFint]
  calc ∑ k ∈ I, ∫ Z : Config N, F k Z ∂(productLaw (lawN N) s N)
      ≤ ∑ k ∈ I, B * ∫ Z : Config N, g k Z ∂(productLaw (lawN N) s N) :=
        Finset.sum_le_sum fun k hk => (hterm k hk).2
    _ = B * ∑ k ∈ I, ∫ Z : Config N, g k Z ∂(productLaw (lawN N) s N) := by
        rw [Finset.mul_sum]
    _ = B * ∫ Z : Config N, ∑ k ∈ I, g k Z ∂(productLaw (lawN N) s N) := by
        rw [integral_finsetSum I (fun k hk => hg_int k hk)]
    _ = B * ((N : ℝ) * ∫ Z : Config N,
          predictionRowMean I (fun k => g k Z) ∂(productLaw (lawN N) s N)) := by
        congr 1
        have hMeq : (fun Z : Config N => ∑ k ∈ I, g k Z) =
            fun Z => (N : ℝ) *
              predictionRowMean I (fun k => g k Z) := by
          funext Z
          unfold predictionRowMean
          field_simp [hNne]
        rw [hMeq, integral_const_mul]
    _ = C * (N : ℝ) ^ η * (signH row N) ^ 2 *
          (∫ Z : Config N, predictionRowMean I (fun k => g k Z)
            ∂(productLaw (lawN N) s N)) := by
        dsimp [B]
        field_simp [hNne]

end RieszChaos.ProofsB.S11M6
