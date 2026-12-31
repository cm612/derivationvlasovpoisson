module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M6Uniform.M6IForceUniform
public import RieszChaos.ProofsB.TwoLaw.M6UniformM6KernelUniform
public import RieszChaos.ProofsB.TwoLaw.M6UniformM6RowSumsUniform
public import RieszChaos.ProofsB.TwoLaw.S10R1R1Engine
public import RieszChaos.ProofsB.TwoLaw.S11M2M2Fiber
public import RieszChaos.ProofsB.TwoLaw.S3GoodMeasure

/-! Version for two laws of
`RieszChaos.ProofsB.M6Uniform.M6IForceUniform`:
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

theorem m6_integral_iForce_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {C0 : ℝ}
    (hbase : GPack α T f lawN lawD)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hC0 : 0 ≤ C0) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        Integrable (fun Z : Config N =>
            ∑ k ∈ predictionIndexSet i j,
              RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
                bareLin row N flow.Φ s n i j Z C0
                  (m2ForceVI α N i Z) k)
          (productLaw (lawN N) s N) ∧
        (∫ Z : Config N,
            ∑ k ∈ predictionIndexSet i j,
              RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
                bareLin row N flow.Φ s n i j Z C0
                  (m2ForceVI α N i Z) k
          ∂(productLaw (lawN N) s N)) ≤
          C * (N : ℝ) ^ η * (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) := by
  intro η hη
  obtain ⟨Cw, hCw0, hevW⟩ :=
    m6_weighted_kernel_le_gen (T := T) hbase hframe hχ hrow hα hd η hη
  obtain ⟨Cb, hCb0, hevB⟩ :=
    m6_integral_bareLin_one_le_gen (T := T) (C0 := C0) hbase hframe hχ hrow hα hd hC0
  refine ⟨Cw * Cb, mul_nonneg hCw0 hCb0, ?_⟩
  filter_upwards [hevW, hevB, eventually_ge_atTop (1 : ℕ)] with N hWN hBN hN
  intro s hs i j hij
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hμprob : IsProbabilityMeasure (oneParticleMeasure ((lawN N) s)) :=
    isProbabilityMeasure_oneParticleMeasure_of_base_gen hbase hframe hs
  have hprob : IsProbabilityMeasure (productLaw (lawN N) s N) := by
    haveI : IsProbabilityMeasure (vlasovMeasure (lawN N) s) := by
      simpa [vlasovMeasure, oneParticleMeasure] using hμprob
    rw [productLaw_eq_pi_gen (lawN := lawN)]; infer_instance
  obtain ⟨Kr, hKr0, hKr⟩ := m6_integral_wbpKPair_bound_gen (T := T) hbase hα
  set I := predictionIndexSet i j
  set J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z
  let A : Config N → Fin N → Fin N → ℝ := fun Z k p =>
    bareLin row N flow.Φ s n i j Z C0 (fun q => if q = p then (1 : ℝ) else 0) k
  let hcoef : Config N → ℝ := fun Z =>
    ∑ k ∈ I, bareLin row N flow.Φ s n i j Z C0 (fun _ => (1 : ℝ)) k
  let F : Config N → ℝ := fun Z =>
    ∑ k ∈ I, RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
      bareLin row N flow.Φ s n i j Z C0 (m2ForceVI α N i Z) k
  have hcoef_meas : Measurable hcoef :=
    Finset.measurable_sum _ fun k _ => m2_measurable_bareLin_one flow row s n i j C0 k
  have hcoef_ind : ∀ (W : Config N) (z : Phase), hcoef (Function.update W i z) = hcoef W := by
    intro W z
    refine Finset.sum_congr rfl fun k hk => ?_
    exact m2_bareLin_update_left row flow.Φ s n i j W z C0 (fun _ => (1 : ℝ)) hk
  have hcoef_nn : ∀ Z, 0 ≤ hcoef Z := by
    intro Z
    refine Finset.sum_nonneg fun k hk => ?_
    exact bareLin_nonneg row flow.Φ s n i j Z hN hrow hC0 (fun q => zero_le_one) hk
  have hcoef_data := hBN s hs i j hij
  have hcoef_int : Integrable hcoef (productLaw (lawN N) s N) := hcoef_data.1
  have hcoef_bound : (∫ Z : Config N, hcoef Z ∂(productLaw (lawN N) s N)) ≤
      Cb * (N : ℝ) ^ (1 + predictionA1 row + predictionKappa) := hcoef_data.2
  
  have hforce_meas : ∀ p : Fin N, Measurable (fun Z : Config N =>
      m2ForceVI α N i Z p) := by
    intro p
    have hpair : Measurable (fun Z : Config N => (Z p, Z i)) :=
      (measurable_pi_apply p).prodMk (measurable_pi_apply i)
    have hK := (measurable_wbpKPair_uncurry α).comp hpair
    unfold m2ForceVI
    exact measurable_const.mul hK
  have hA_meas : ∀ k p, Measurable (fun Z : Config N => A Z k p) := fun k p =>
    measurable_bareLin_basis flow row s n i j C0 p k
  have hbareForce_meas : ∀ k, Measurable (fun Z : Config N =>
      bareLin row N flow.Φ s n i j Z C0 (m2ForceVI α N i Z) k) := by
    intro k
    have heq : (fun Z : Config N =>
        bareLin row N flow.Φ s n i j Z C0 (m2ForceVI α N i Z) k) =
        fun Z : Config N => ∑ p : Fin N, m2ForceVI α N i Z p * A Z k p := by
      funext Z
      exact bareLin_eq_sum_basis row flow.Φ s n i j Z C0 (m2ForceVI α N i Z) k
    rw [heq]
    exact Finset.measurable_sum _ fun p _ => (hforce_meas p).mul (hA_meas k p)
  have hJmeas : ∀ k, Measurable (fun Z : Config N =>
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z) := by
    intro k
    have := measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) i k
    simpa [predictionJMatrix] using this
  have hF_meas : Measurable F :=
    Finset.measurable_sum _ fun k _ => (hJmeas k).mul (hbareForce_meas k)
  have hF_nn : ∀ Z, 0 ≤ F Z := by
    intro Z
    refine Finset.sum_nonneg fun k hk => ?_
    have hJnn := RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl)
      flow.Φ s i k Z
    have hFnn : ∀ p, 0 ≤ m2ForceVI α N i Z p := fun p => by
      unfold m2ForceVI wbpKPair; positivity
    exact mul_nonneg hJnn (bareLin_nonneg row flow.Φ s n i j Z hN hrow hC0 hFnn hk)
  
  have hκ_eq : ∀ (W : Config N) (z : Phase),
      F (Function.update W i z) =
        (1 / (N : ℝ)) ^ 2 * ∑ k ∈ I, ∑ p ∈ I,
          A W k p * (predictionJKernel row N (signB row N) flow.Φ s z (W k) *
            wbpKPair α (W p) z) := by
    intro W z
    have hinner : ∀ k, k ∈ I →
        RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k
            (Function.update W i z) *
          bareLin row N flow.Φ s n i j (Function.update W i z) C0
            (m2ForceVI α N i (Function.update W i z)) k =
          (1 / (N : ℝ)) * (predictionJKernel row N (signB row N) flow.Φ s z (W k) *
            ∑ p ∈ I, A W k p * ((1 / (N : ℝ)) * wbpKPair α (W p) z)) := by
      intro k hk
      have hkI : k ∈ I := hk
      have hki : k ≠ i := (mem_predictionIndexSet.mp hkI).1
      have hJ := m2_predictionJ_update_self row (signB row N) flow.Φ s W i k z hki
      have hBL : bareLin row N flow.Φ s n i j (Function.update W i z) C0
            (m2ForceVI α N i (Function.update W i z)) k =
          (1 / (N : ℝ)) * ∑ p ∈ I, A W k p * wbpKPair α (W p) z := by
        rw [bareLin_eq_sum_basis row flow.Φ s n i j (Function.update W i z) C0
          (m2ForceVI α N i (Function.update W i z)) k]
        calc ∑ p : Fin N, m2ForceVI α N i (Function.update W i z) p *
              A (Function.update W i z) k p
            = ∑ p ∈ I, m2ForceVI α N i (Function.update W i z) p *
                A (Function.update W i z) k p := by
              refine Eq.symm ?_
              refine Finset.sum_subset (s₁ := I) (s₂ := Finset.univ)
                (f := fun p => m2ForceVI α N i (Function.update W i z) p *
                  A (Function.update W i z) k p) (Finset.subset_univ I) ?_
              intro p _ hp
              dsimp only [A]
              rw [m2_bareLin_basis_eq_zero_of_not_mem row flow.Φ s n i j
                (Function.update W i z) C0 hp hkI]
              ring
          _ = ∑ p ∈ I, ((1 / (N : ℝ)) * wbpKPair α (W p) z) * A W k p := by
              refine Finset.sum_congr rfl fun p hp => ?_
              have hpi : p ≠ i := (mem_predictionIndexSet.mp hp).1
              have hforce : m2ForceVI α N i (Function.update W i z) p =
                  (1 / (N : ℝ)) * wbpKPair α (W p) z := by
                unfold m2ForceVI
                rw [Function.update_of_ne hpi, Function.update_self]
              have hAeq : A (Function.update W i z) k p = A W k p := by
                dsimp only [A]
                exact m2_bareLin_update_left row flow.Φ s n i j W z C0
                  (fun q => if q = p then (1 : ℝ) else 0) hkI
              rw [hforce, hAeq]
          _ = (1 / (N : ℝ)) * ∑ p ∈ I, A W k p * wbpKPair α (W p) z := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by ring
      rw [hJ, hBL]
      have hsum : (∑ x ∈ I, A W k x * ((1 / (N : ℝ)) * wbpKPair α (W x) z))
          = (1 / (N : ℝ)) * ∑ x ∈ I, A W k x * wbpKPair α (W x) z := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hsum]
      ring
    unfold F
    calc ∑ k ∈ I, RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k
          (Function.update W i z) *
        bareLin row N flow.Φ s n i j (Function.update W i z) C0
          (m2ForceVI α N i (Function.update W i z)) k
        = ∑ k ∈ I, (1 / (N : ℝ)) *
            (predictionJKernel row N (signB row N) flow.Φ s z (W k) *
              ∑ p ∈ I, A W k p * ((1 / (N : ℝ)) * wbpKPair α (W p) z)) :=
          Finset.sum_congr rfl fun k hk => hinner k hk
      _ = (1 / (N : ℝ)) ^ 2 * ∑ k ∈ I, ∑ p ∈ I,
            A W k p * (predictionJKernel row N (signB row N) flow.Φ s z (W k) *
              wbpKPair α (W p) z) := by
          have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
          calc ∑ k ∈ I, (1 / (N : ℝ)) *
              (predictionJKernel row N (signB row N) flow.Φ s z (W k) *
                ∑ p ∈ I, A W k p * ((1 / (N : ℝ)) * wbpKPair α (W p) z))
              = ∑ k ∈ I, (1 / (N : ℝ)) ^ 2 * ∑ p ∈ I,
                  A W k p * (predictionJKernel row N (signB row N) flow.Φ s z (W k) *
                    wbpKPair α (W p) z) := by
                refine Finset.sum_congr rfl fun k hk => ?_
                have hsum : (∑ p ∈ I, A W k p * ((1 / (N : ℝ)) * wbpKPair α (W p) z))
                    = (1 / (N : ℝ)) * ∑ p ∈ I,
                        A W k p * wbpKPair α (W p) z := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun p _ => by ring
                rw [hsum]
                have hK : predictionJKernel row N (signB row N) flow.Φ s z (W k) *
                    ((1 / (N : ℝ)) * ∑ p ∈ I, A W k p * wbpKPair α (W p) z)
                    = (∑ p ∈ I, A W k p * wbpKPair α (W p) z) *
                        ((1 / (N : ℝ)) *
                          predictionJKernel row N (signB row N) flow.Φ s z (W k)) := by
                  ring
                rw [hK]
                calc (1 / (N : ℝ)) * ((∑ p ∈ I, A W k p * wbpKPair α (W p) z) *
                      ((1 / (N : ℝ)) * predictionJKernel row N (signB row N) flow.Φ s z (W k)))
                    = (1 / (N : ℝ)) ^ 2 * (predictionJKernel row N (signB row N) flow.Φ s z (W k) *
                        ∑ p ∈ I, A W k p * wbpKPair α (W p) z) := by ring
                  _ = (1 / (N : ℝ)) ^ 2 * ∑ p ∈ I,
                        A W k p * (predictionJKernel row N (signB row N) flow.Φ s z (W k) *
                          wbpKPair α (W p) z) := by
                        congr 1
                        rw [Finset.mul_sum]
                        exact Finset.sum_congr rfl fun p _ => by ring
            _ = (1 / (N : ℝ)) ^ 2 * ∑ k ∈ I, ∑ p ∈ I,
                  A W k p * (predictionJKernel row N (signB row N) flow.Φ s z (W k) *
                    wbpKPair α (W p) z) := by
                rw [Finset.mul_sum]
  let κ : Config N → Phase → ℝ := fun W z => F (Function.update W i z)
  have hκ_nn : ∀ W z, 0 ≤ κ W z := fun W z => hF_nn _
  have hκ_eq' : ∀ W z, κ W z = (1 / (N : ℝ)) ^ 2 * ∑ k ∈ I, ∑ p ∈ I,
      A W k p * (predictionJKernel row N (signB row N) flow.Φ s z (W k) *
        wbpKPair α (W p) z) := fun W z => hκ_eq W z
  have hJnn : ∀ (W : Config N) (k : Fin N) (z : Phase),
      0 ≤ predictionJKernel row N (signB row N) flow.Φ s z (W k) := fun W k z =>
    RieszChaos.ProofsB.S10.R1.predictionJKernel_nonneg_of_signRow hrow hN (Or.inl rfl) flow.Φ s z (W k)
  have hKeqpt : ∀ (W : Config N) (p : Fin N) (z : Phase),
      ‖rieszKernel α (position z - position (W p))‖ = wbpKPair α (W p) z := by
    intro W p z
    unfold wbpKPair
    have hsub : position (W p) - position z = -(position z - position (W p)) := by abel
    rw [hsub, rieszKernel_neg, norm_neg]
  have hker_pair_D : ∀ (W : Config N) (k p : Fin N),
      Integrable (fun z : Phase =>
        predictionJKernel row N (signB row N) flow.Φ s z (W k) *
          wbpKPair α (W p) z) (oneParticleMeasure ((lawD s))) := by
    intro W k p
    have hKmeas : Measurable (fun z : Phase =>
        predictionJKernel row N (signB row N) flow.Φ s z (W k)) := by
      have hmeas_pair :=
        RieszChaos.ProofsB.S10.R1.measurable_predictionJKernel_phasepair_of_signRow
          flow s hrow hN (signB_pos' row hN)
      have hpair : Measurable (fun z : Phase => (z, W k)) :=
        measurable_id.prodMk (measurable_const : Measurable fun _ : Phase => W k)
      have hcomp := hmeas_pair.comp hpair
      simpa [Function.comp_def] using hcomp
    have hKbd : ∀ z : Phase,
        ‖predictionJKernel row N (signB row N) flow.Φ s z (W k)‖ ≤ 130 * (N : ℝ) ^ 2 := by
      intro z
      have hle := RieszChaos.ProofsB.S10.R1.predictionJKernel_le_poly_gen
        hframe hrow hN (Or.inl rfl) hs z (W k)
      rw [Real.norm_eq_abs, abs_of_nonneg (hJnn W k z)]
      exact hle
    have hwint := (hKr s hs (W p)).1
    have hprod := hwint.bdd_mul hKmeas.aestronglyMeasurable (Eventually.of_forall hKbd)
    refine hprod.congr (Eventually.of_forall fun z => ?_)
    ring
  have hker_pair_int : ∀ (W : Config N) (k p : Fin N),
      Integrable (fun z : Phase =>
        predictionJKernel row N (signB row N) flow.Φ s z (W k) *
          wbpKPair α (W p) z) (oneParticleMeasure ((lawN N) s)) := by
    intro W k p
    exact (hbase.integral_lawN_le N (profileTimeInterval_subset hs)
      (fun z => mul_nonneg (hJnn W k z) (by unfold wbpKPair; positivity))
      (hker_pair_D W k p)).1
  have hκ_int : ∀ W, Integrable (κ W) (oneParticleMeasure ((lawN N) s)) := by
    intro W
    have heq : (fun z : Phase => κ W z) = fun z => (1 / (N : ℝ)) ^ 2 *
        ∑ k ∈ I, ∑ p ∈ I, A W k p *
          (predictionJKernel row N (signB row N) flow.Φ s z (W k) *
            wbpKPair α (W p) z) := funext (hκ_eq' W)
    change Integrable (fun z : Phase => κ W z) (oneParticleMeasure ((lawN N) s))
    rw [heq]
    refine Integrable.const_mul ?_ _
    refine integrable_finset_sum' I fun k _ => integrable_finset_sum' I fun p _ => ?_
    exact (hker_pair_int W k p).const_mul _
  have hA_nn : ∀ W k p, k ∈ I → p ∈ I → 0 ≤ A W k p := by
    intro W k p hk hp
    exact bareLin_nonneg row flow.Φ s n i j W hN hrow hC0
      (fun q => by split_ifs <;> norm_num) hk
  have hκ_bound : ∀ W, (∫ z : Phase, κ W z ∂(oneParticleMeasure ((lawN N) s))) ≤
      (Cw * (N : ℝ) ^ η / (N : ℝ) ^ 2) * hcoef W := by
    intro W
    rw [show (fun z : Phase => κ W z) = fun z => (1 / (N : ℝ)) ^ 2 *
        ∑ k ∈ I, ∑ p ∈ I, A W k p *
          (predictionJKernel row N (signB row N) flow.Φ s z (W k) *
            wbpKPair α (W p) z) from funext (hκ_eq' W)]
    rw [integral_const_mul]
    have hint_kp : ∀ k ∈ I, Integrable (fun z : Phase =>
        ∑ p ∈ I, A W k p *
          (predictionJKernel row N (signB row N) flow.Φ s z (W k) *
            wbpKPair α (W p) z)) (oneParticleMeasure ((lawN N) s)) := by
      intro k hk
      exact integrable_finset_sum' I fun p _ => (hker_pair_int W k p).const_mul _
    have hIntEq : (∫ z : Phase, ∑ k ∈ I, ∑ p ∈ I, A W k p *
          (predictionJKernel row N (signB row N) flow.Φ s z (W k) *
            wbpKPair α (W p) z) ∂(oneParticleMeasure ((lawN N) s))) =
        ∑ k ∈ I, ∑ p ∈ I, A W k p *
          (∫ z : Phase, predictionJKernel row N (signB row N) flow.Φ s z (W k) *
            wbpKPair α (W p) z ∂(oneParticleMeasure ((lawN N) s))) := by
      rw [integral_finsetSum I hint_kp]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [integral_finsetSum I (fun p _ => (hker_pair_int W k p).const_mul _)]
      refine Finset.sum_congr rfl fun p _ => ?_
      exact integral_const_mul _ _
    rw [hIntEq]
    have hpair_bound : ∀ k p : Fin N,
        (∫ z : Phase, predictionJKernel row N (signB row N) flow.Φ s z (W k) *
          wbpKPair α (W p) z ∂(oneParticleMeasure ((lawN N) s))) ≤ Cw * (N : ℝ) ^ η := by
      intro k p
      have hEqInt : (∫ z : Phase, predictionJKernel row N (signB row N) flow.Φ s z (W k) *
            wbpKPair α (W p) z ∂(oneParticleMeasure ((lawN N) s))) =
          ∫ z : Phase, predictionJKernel row N (signB row N) flow.Φ s (W k) z *
            ‖rieszKernel α (position z - position (W p))‖
            ∂(oneParticleMeasure ((lawN N) s)) := by
        apply integral_congr_ae
        filter_upwards with z
        rw [m2_predictionJKernel_comm row N (signB row N) flow.Φ s z (W k)]
        unfold wbpKPair
        have hsub : position (W p) - position z =
            -(position z - position (W p)) := by abel
        rw [hsub, rieszKernel_neg, norm_neg]
      rw [hEqInt]
      have h := hWN s hs (signB row N) (Or.inl rfl) (W k) (position (W p))
      have hgD : Integrable (fun z : Phase =>
          predictionJKernel row N (signB row N) flow.Φ s (W k) z *
            ‖rieszKernel α (position z - position (W p))‖) (oneParticleMeasure ((lawD s))) := by
        refine (hker_pair_D W k p).congr (Eventually.of_forall fun z => ?_)
        simp only [hKeqpt W p z, m2_predictionJKernel_comm row N (signB row N) flow.Φ s z (W k)]
      have hmono := integral_mono_measure (hbase.oneParticle_le N (profileTimeInterval_subset hs))
        (Filter.Eventually.of_forall fun z => mul_nonneg (RieszChaos.ProofsB.S10.R1.predictionJKernel_nonneg_of_signRow hrow hN (Or.inl rfl) flow.Φ s (W k) z) (norm_nonneg _)) hgD
      exact hmono.trans h
    have hInt_le : (∑ k ∈ I, ∑ p ∈ I, A W k p *
          (∫ z : Phase, predictionJKernel row N (signB row N) flow.Φ s z (W k) *
            wbpKPair α (W p) z ∂(oneParticleMeasure ((lawN N) s)))) ≤
        (Cw * (N : ℝ) ^ η) * ∑ k ∈ I, ∑ p ∈ I, A W k p := by
      have h1 : ∀ k ∈ I, (∑ p ∈ I, A W k p *
            (∫ z : Phase, predictionJKernel row N (signB row N) flow.Φ s z (W k) *
              wbpKPair α (W p) z ∂(oneParticleMeasure ((lawN N) s)))) ≤
          (Cw * (N : ℝ) ^ η) * ∑ p ∈ I, A W k p := by
        intro k hk
        calc ∑ p ∈ I, A W k p *
              (∫ z : Phase, predictionJKernel row N (signB row N) flow.Φ s z (W k) *
                wbpKPair α (W p) z ∂(oneParticleMeasure ((lawN N) s)))
            ≤ ∑ p ∈ I, A W k p * (Cw * (N : ℝ) ^ η) := by
              refine Finset.sum_le_sum fun p hp => ?_
              exact mul_le_mul_of_nonneg_left (hpair_bound k p) (hA_nn W k p hk hp)
          _ = (Cw * (N : ℝ) ^ η) * ∑ p ∈ I, A W k p := by
              rw [← Finset.sum_mul, mul_comm]
      calc ∑ k ∈ I, ∑ p ∈ I, A W k p *
            (∫ z : Phase, predictionJKernel row N (signB row N) flow.Φ s z (W k) *
              wbpKPair α (W p) z ∂(oneParticleMeasure ((lawN N) s)))
          ≤ ∑ k ∈ I, (Cw * (N : ℝ) ^ η) * ∑ p ∈ I, A W k p :=
            Finset.sum_le_sum h1
        _ = (Cw * (N : ℝ) ^ η) * ∑ k ∈ I, ∑ p ∈ I, A W k p := by
            rw [Finset.mul_sum]
    have hA_sum : ∀ k, k ∈ I → ∑ p ∈ I, A W k p =
        bareLin row N flow.Φ s n i j W C0 (fun _ => (1 : ℝ)) k := by
      intro k hk
      rw [m2_bareLin_one_eq_sum_basis row flow.Φ s n i j W C0 k]
      have hdrop : (∑ p : Fin N, A W k p) = ∑ p ∈ I, A W k p := by
        refine Eq.symm ?_
        refine Finset.sum_subset (s₁ := I) (s₂ := Finset.univ)
          (f := fun p => A W k p) (Finset.subset_univ I) ?_
        intro p _ hp
        dsimp only [A]
        exact m2_bareLin_basis_eq_zero_of_not_mem row flow.Φ s n i j W C0 hp hk
      exact hdrop.symm
    have hdouble : ∑ k ∈ I, ∑ p ∈ I, A W k p = hcoef W := by
      dsimp [hcoef]
      exact Finset.sum_congr rfl fun k hk => hA_sum k hk
    calc (1 / (N : ℝ)) ^ 2 * (∑ k ∈ I, ∑ p ∈ I, A W k p *
          (∫ z : Phase, predictionJKernel row N (signB row N) flow.Φ s z (W k) *
            wbpKPair α (W p) z ∂(oneParticleMeasure ((lawN N) s))))
        ≤ (1 / (N : ℝ)) ^ 2 * ((Cw * (N : ℝ) ^ η) * ∑ k ∈ I, ∑ p ∈ I, A W k p) :=
          mul_le_mul_of_nonneg_left hInt_le (by positivity)
      _ = (Cw * (N : ℝ) ^ η / (N : ℝ) ^ 2) * hcoef W := by
          rw [hdouble]
          have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
          field_simp [hNne]
  have hmain := fiber_bound_mul_gen (lawN := lawN) (i := i) hμprob
    (g := fun _ => (1 : ℝ)) (F := F) (κ := κ)
    (h := hcoef) (B := Cw * (N : ℝ) ^ η / (N : ℝ) ^ 2)
    (by positivity) measurable_const (fun W z => rfl) (fun Z => zero_le_one)
    hcoef_meas hcoef_ind hcoef_nn (by simpa [mul_one] using hcoef_int)
    hF_meas hF_nn (fun W z => by dsimp [κ]; rw [mul_one])
    hκ_nn hκ_int hκ_bound
  refine ⟨hmain.1, ?_⟩
  have hle := hmain.2
  simp only [mul_one] at hle
  calc (∫ Z : Config N, F Z ∂(productLaw (lawN N) s N))
      ≤ (Cw * (N : ℝ) ^ η / (N : ℝ) ^ 2) * (∫ Z : Config N, hcoef Z ∂(productLaw (lawN N) s N)) := hle
    _ ≤ (Cw * (N : ℝ) ^ η / (N : ℝ) ^ 2) *
          (Cb * (N : ℝ) ^ (1 + predictionA1 row + predictionKappa)) := by
        refine mul_le_mul_of_nonneg_left hcoef_bound (by positivity)
    _ = Cw * Cb * (N : ℝ) ^ η * (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) := by
        have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
        have hsplit : (N : ℝ) ^ (1 + predictionA1 row + predictionKappa) =
            (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (predictionA1 row + predictionKappa) := by
          rw [show (1 : ℝ) + predictionA1 row + predictionKappa =
            1 + (predictionA1 row + predictionKappa) by ring, Real.rpow_add hNpos]
        rw [hsplit, Real.rpow_one]
        field_simp [hNne]

end RieszChaos.ProofsB.S11M6
