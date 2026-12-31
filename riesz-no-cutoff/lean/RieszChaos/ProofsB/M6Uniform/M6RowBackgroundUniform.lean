module

public import RieszChaos.ProofsB.S11.M2.M2RowBackground
public import RieszChaos.ProofsB.M6Uniform.M6FiberNoIJUniform
public import RieszChaos.ProofsB.M6Uniform.M6IForceUniform
public import RieszChaos.ProofsB.M6Uniform.M6TailForceUniform

/-!
# m6: uniform-in-`s` `row_background` field

Uniform-in-`s` form of `m2_row_background_proved`: the constant precedes the
single eventual-in-`N` quantifier, `s ∈ [0,T]` is quantified inside it, and
the `row_mean` hypothesis has the same uniform shape.  Uses the uniform
`m6_integral_weighted_noIJ_le`, `m6_integral_iForce_le` and
`m6_integral_forceTail_le`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11M6

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.S11.M2

/-- The exponent of the bare-force terms: `N^{a_1+κ}/N ≤ h² (b')^{1+d}` in
both rows. -/
lemma m2_forceTerm_le_target (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) ≤
      (signH row N) ^ 2 * (signBPrime row N) ^ (1 + (row.d : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hexp : predictionA1 row + predictionKappa - 1 ≤
      -2 * (row.h : ℝ) + -(1 + (row.d : ℝ)) * (row.bPrime : ℝ) := by
    have h0 : predictionA1 row + predictionKappa - 1 + 2 * (row.h : ℝ) +
        (1 + (row.d : ℝ)) * (row.bPrime : ℝ) ≤ 0 := by
      unfold predictionA1 predictionKappa
      rcases hrow with rfl | rfl <;>
        norm_num [scalesRowSubcritical, scalesRowCoulomb]
    linarith
  have h1 : (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) =
      (N : ℝ) ^ (predictionA1 row + predictionKappa - 1) := by
    have hsub := Real.rpow_sub hNpos (predictionA1 row + predictionKappa) 1
    rw [Real.rpow_one] at hsub
    exact hsub.symm
  rw [h1]
  have hrhs : (signH row N) ^ 2 * (signBPrime row N) ^ (1 + (row.d : ℝ)) =
      (N : ℝ) ^ (-2 * (row.h : ℝ) + -(1 + (row.d : ℝ)) * (row.bPrime : ℝ)) := by
    have hH : (signH row N) ^ 2 = (N : ℝ) ^ (-2 * (row.h : ℝ)) := by
      unfold signH lengthScale
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      congr 1
      push_cast
      ring
    have hB : (signBPrime row N) ^ (1 + (row.d : ℝ)) =
        (N : ℝ) ^ (-(1 + (row.d : ℝ)) * (row.bPrime : ℝ)) := by
      unfold signBPrime lengthScale
      rw [← Real.rpow_mul hNpos.le]
      congr 1
      ring
    rw [hH, hB, ← Real.rpow_add hNpos]
  rw [hrhs]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hexp

/-- The official `row_background` field, conditional on the official
`row_mean` inequality for `Verr^{-j}`. -/
theorem m6_row_background_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {C0 : ℝ}
    (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hC0 : 0 ≤ C0)
    (hRowMean : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        (signH row N) ^ 2 *
            (∫ Z : Config N,
              predictionRowMean (predictionIndexSet i j)
                (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
                ∂(productLaw f s N)) ≤
          ((n : ℝ) + C0) * C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
              (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
              (N : ℝ)⁻¹)) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        Integrable (fun Z : Config N =>
          (∑ k ∈ predictionIndexSet i j,
            RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
              predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k))
          (productLaw f s N) ∧
        (∫ Z : Config N,
            (∑ k ∈ predictionIndexSet i j,
              RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
                predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k)
            ∂(productLaw f s N)) ≤
          C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
              (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
              (N : ℝ)⁻¹) := by
  intro η hη
  let η1 : ℝ := η / 2
  have hη1pos : 0 < η1 := by dsimp [η1]; positivity
  have hη1le : η1 ≤ η := by dsimp [η1]; linarith
  obtain ⟨Cw, hCw0, hW_ev⟩ :=
    m6_integral_weighted_noIJ_le (T := T) (n := n) hbase hframe hχ hrow hα hd hC0 η1 hη1pos
  obtain ⟨Ci, hCi0, hI_ev⟩ :=
    m6_integral_iForce_le (T := T) (n := n) hbase hframe hχ hrow hα hd hC0 η1 hη1pos
  obtain ⟨Ct, hCt0, hT_ev⟩ :=
    m6_integral_forceTail_le (T := T) (n := n) hbase hframe hχ hrow hα hd η1 hη1pos
  obtain ⟨Cr, hCr0, hR_ev⟩ := hRowMean η1 hη1pos
  let K : ℝ := ((n : ℝ) + C0) * Cr + C0 * Ct + C0 * Ct
  have hK0 : 0 ≤ K := by
    have hnC : 0 ≤ (n : ℝ) + C0 := by positivity
    dsimp [K]
    positivity
  refine ⟨Cw * K + Ci, add_nonneg (mul_nonneg hCw0 hK0) hCi0, ?_⟩
  filter_upwards [hW_ev, hI_ev, hT_ev, hR_ev, eventually_ge_atTop (1 : ℕ)]
    with N hWN hIN hTN hRN hN
  intro s hs i j hij
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hμprob : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
    isProbabilityMeasure_oneParticleMeasure_of_base hbase hframe hs
  have hprob : IsProbabilityMeasure (productLaw f s N) := by
    haveI : IsProbabilityMeasure (vlasovMeasure f s) := by
      simpa [vlasovMeasure, oneParticleMeasure] using hμprob
    rw [productLaw_eq_pi]; infer_instance
  have hα2 : α ≤ 2 := by
    have hd0 : 0 ≤ (row.d : ℝ) := by
      rcases hrow with rfl | rfl <;>
        norm_num [scalesRowSubcritical, scalesRowCoulomb]
    linarith
  have hh0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hh1 : signH row N ≤ 1 := signH_le_one'' row hrow hN
  let Tt : ℝ := (signH row N) ^ 2 * (signBPrime row N) ^ (1 + (row.d : ℝ)) +
    (signH row N) ^ 4 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹
  have hTt0 : 0 ≤ Tt := by
    dsimp [Tt]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (signBPrime_pos' row hN).le _)
    · exact mul_nonneg (pow_nonneg hh0 4) (Real.rpow_nonneg (signB_pos' row hN).le _)
    · positivity
  let F1 : Config N → ℝ := fun Z =>
    ∑ k ∈ predictionIndexSet i j,
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
        m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k
  let F2 : Config N → ℝ := fun Z =>
    ∑ k ∈ predictionIndexSet i j,
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
        bareLin row N flow.Φ s n i j Z C0 (m2ForceVI α N i Z) k
  let softJ : Config N → ℝ := fun Z =>
    ∑ k ∈ predictionIndexSet i j,
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
        predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k
  let tailI : Config N → ℝ := fun Z =>
    predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar
        (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j) (n - 1) (m2ForceDirected α N i Z)) k)
  let tailJ : Config N → ℝ := fun Z =>
    predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar
        (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j) (n - 1) (m2ForceDirected α N j Z)) k)
  -- measurability of the summands
  have hJmeas : ∀ k : Fin N, Measurable (fun Z : Config N =>
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z) := by
    intro k
    have := measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) i k
    simpa [predictionJMatrix] using this
  have hVmeas : ∀ k : Fin N, Measurable (fun Z : Config N =>
      predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k) :=
    fun k => m2_measurable_predictionVerrSoft (flow := flow) hbase hχ hrow hN hs i j C0 k
  have hsoft_meas : Measurable softJ :=
    Finset.measurable_sum _ fun k _ => (hJmeas k).mul (hVmeas k)
  have hsoft_nn : ∀ Z, 0 ≤ softJ Z := by
    intro Z
    refine Finset.sum_nonneg fun k hk => ?_
    have hJnn := RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl)
      flow.Φ s i k Z
    have hVnn : 0 ≤ predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k :=
      m2_predictionVerrSoft_nonneg (flow := flow) (C0 := C0) hrow hN hC0 k hk
    exact mul_nonneg hJnn hVnn
  -- pointwise domination by F1 + F2
  have hpoint_le : ∀ Z, softJ Z ≤ F1 Z + F2 Z := by
    intro Z
    dsimp only [softJ, F1, F2]
    calc ∑ k ∈ predictionIndexSet i j,
          RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
            predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k
        ≤ ∑ k ∈ predictionIndexSet i j,
            (RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
                m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k +
              RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
                bareLin row N flow.Φ s n i j Z C0 (m2ForceVI α N i Z) k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hJnn := RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl)
            flow.Φ s i k Z
          have hle : predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k ≤
              m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k +
                bareLin row N flow.Φ s n i j Z C0 (m2ForceVI α N i Z) k :=
            m2VerrSoft_le_noIJ_add_iForce (flow := flow) (C0 := C0) hrow hN hC0 hij hk
          calc RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
                predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k
              ≤ RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
                  (m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k +
                    bareLin row N flow.Φ s n i j Z C0 (m2ForceVI α N i Z) k) :=
                mul_le_mul_of_nonneg_left hle hJnn
            _ = _ := by ring
      _ = _ := by rw [Finset.sum_add_distrib]
  have hpoint_norm : ∀ Z, ‖softJ Z‖ ≤ F1 Z + F2 Z := by
    intro Z
    rw [Real.norm_eq_abs, abs_of_nonneg (hsoft_nn Z)]
    exact hpoint_le Z
  -- integrability
  have hF1_int : Integrable F1 (productLaw f s N) :=
    m2_integrable_weighted_noIJ hbase hframe hχ hrow hα hα2 hs hN i j C0 hij
  have hF2_int : Integrable F2 (productLaw f s N) :=
    m2_integrable_iForce hbase hframe hχ hrow hα hd hα2 hs hN i j C0 hC0
  have hdom_int : Integrable (fun Z => F1 Z + F2 Z) (productLaw f s N) :=
    hF1_int.add hF2_int
  have hsoft_int : Integrable softJ (productLaw f s N) :=
    Integrable.mono' hdom_int hsoft_meas.aestronglyMeasurable
      (Eventually.of_forall hpoint_norm)
  -- tail bounds and integrability
  have hiI : i ∉ predictionIndexSet i j := by simp
  have hjI : j ∉ predictionIndexSet i j := by simp
  have hTin : Integrable tailI (productLaw f s N) := (hTN s hs i j i hij hiI).1
  have hTjn : Integrable tailJ (productLaw f s N) := (hTN s hs i j j hij hjI).1
  have hTib : (∫ Z : Config N, tailI Z ∂(productLaw f s N)) ≤
      Ct * (N : ℝ) ^ η1 * (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) :=
    (hTN s hs i j i hij hiI).2
  have hTjb : (∫ Z : Config N, tailJ Z ∂(productLaw f s N)) ≤
      Ct * (N : ℝ) ^ η1 * (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) :=
    (hTN s hs i j j hij hjI).2
  have hTinn : 0 ≤ ∫ Z : Config N, tailI Z ∂(productLaw f s N) := by
    refine integral_nonneg ?_
    intro Z
    dsimp only [tailI]
    unfold predictionRowMean
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk => ?_)
    have hJ0nn : ∀ u v, u ∈ predictionIndexSet i j → v ∈ predictionIndexSet i j →
        0 ≤ predictionJMatrix row N (signB row N) flow.Φ s Z u v := fun u v _ _ =>
      RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s u v Z
    have hJ1nn : ∀ u v, u ∈ predictionIndexSet i j → v ∈ predictionIndexSet i j →
        0 ≤ predictionJMatrix row N (signBPrime row N) flow.Φ s Z u v := fun u v _ _ =>
      RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s u v Z
    have hforce_nn : ∀ p ∈ predictionIndexSet i j, 0 ≤ m2ForceDirected α N i Z p := by
      intro p _
      unfold m2ForceDirected wbpKPair
      positivity
    have hpow_nn : ∀ p ∈ predictionIndexSet i j,
        0 ≤ predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j) (n - 1) (m2ForceDirected α N i Z) p :=
      fun p hp => predictionBStarPow_nonneg hJ0nn hforce_nn (n - 1) p hp
    exact predictionBStar_nonneg hJ1nn hpow_nn k hk
  have hTjnn : 0 ≤ ∫ Z : Config N, tailJ Z ∂(productLaw f s N) := by
    refine integral_nonneg ?_
    intro Z
    dsimp only [tailJ]
    unfold predictionRowMean
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk => ?_)
    have hJ0nn : ∀ u v, u ∈ predictionIndexSet i j → v ∈ predictionIndexSet i j →
        0 ≤ predictionJMatrix row N (signB row N) flow.Φ s Z u v := fun u v _ _ =>
      RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s u v Z
    have hJ1nn : ∀ u v, u ∈ predictionIndexSet i j → v ∈ predictionIndexSet i j →
        0 ≤ predictionJMatrix row N (signBPrime row N) flow.Φ s Z u v := fun u v _ _ =>
      RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s u v Z
    have hforce_nn : ∀ p ∈ predictionIndexSet i j, 0 ≤ m2ForceDirected α N j Z p := by
      intro p _
      unfold m2ForceDirected wbpKPair
      positivity
    have hpow_nn : ∀ p ∈ predictionIndexSet i j,
        0 ≤ predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j) (n - 1) (m2ForceDirected α N j Z) p :=
      fun p hp => predictionBStarPow_nonneg hJ0nn hforce_nn (n - 1) p hp
    exact predictionBStar_nonneg hJ1nn hpow_nn k hk
  -- row-mean comparison `Verr^{NoIJ} ≤ Verr^{-j} + C0 (tail_i + tail_j)`
  have hrowMean_le : ∀ Z : Config N,
      predictionRowMean (predictionIndexSet i j)
        (fun k => m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k) ≤
      predictionRowMean (predictionIndexSet i j)
        (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) +
      C0 * (tailI Z + tailJ Z) := by
    intro Z
    have hpt : ∀ k ∈ predictionIndexSet i j,
        m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k ≤
          predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k +
            C0 * predictionBStar
              (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
              (predictionIndexSet i j)
              (predictionBStarPow
                (predictionJMatrix row N (signB row N) flow.Φ s Z)
                (predictionIndexSet i j) (n - 1)
                (fun p => m2ForceVI α N i Z p + m2ForceVJ α N j Z p)) k := by
      intro k hk
      exact m2VerrNoIJ_le_noJ_add_tailForce (flow := flow) hrow hN hC0 hij hk
    have hsplit : (fun k => predictionBStar
          (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (predictionBStarPow
            (predictionJMatrix row N (signB row N) flow.Φ s Z)
            (predictionIndexSet i j) (n - 1)
            (fun p => m2ForceVI α N i Z p + m2ForceVJ α N j Z p)) k) =
        fun k => predictionBStar
            (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
            (predictionIndexSet i j)
            (predictionBStarPow
              (predictionJMatrix row N (signB row N) flow.Φ s Z)
              (predictionIndexSet i j) (n - 1)
              (m2ForceDirected α N i Z)) k +
          predictionBStar
            (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
            (predictionIndexSet i j)
            (predictionBStarPow
              (predictionJMatrix row N (signB row N) flow.Φ s Z)
              (predictionIndexSet i j) (n - 1)
              (m2ForceDirected α N j Z)) k := by
      funext k
      have hf : (fun p => m2ForceVI α N i Z p + m2ForceVJ α N j Z p) =
          fun p => m2ForceDirected α N i Z p + m2ForceDirected α N j Z p := by
        funext p
        rw [m2ForceVI_eq_directed, m2ForceVJ_eq_directed]
      rw [hf, m2_predictionBStarPow_add_vec
        (predictionJMatrix row N (signB row N) flow.Φ s Z) (predictionIndexSet i j)
        (m2ForceDirected α N i Z) (m2ForceDirected α N j Z) (n - 1),
        predictionBStar_add]
    calc predictionRowMean (predictionIndexSet i j)
          (fun k => m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k)
        ≤ predictionRowMean (predictionIndexSet i j)
            (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k +
              C0 * predictionBStar
                (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
                (predictionIndexSet i j)
                (predictionBStarPow
                  (predictionJMatrix row N (signB row N) flow.Φ s Z)
                  (predictionIndexSet i j) (n - 1)
                  (fun p => m2ForceVI α N i Z p + m2ForceVJ α N j Z p)) k) := by
          unfold predictionRowMean
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun k hk => hpt k hk
      _ = predictionRowMean (predictionIndexSet i j)
            (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) +
          predictionRowMean (predictionIndexSet i j)
            (fun k => C0 * predictionBStar
              (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
              (predictionIndexSet i j)
              (predictionBStarPow
                (predictionJMatrix row N (signB row N) flow.Φ s Z)
                (predictionIndexSet i j) (n - 1)
                (fun p => m2ForceVI α N i Z p + m2ForceVJ α N j Z p)) k) :=
          predictionRowMean_add _ _ _
      _ = predictionRowMean (predictionIndexSet i j)
            (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) +
          C0 * predictionRowMean (predictionIndexSet i j)
            (fun k => predictionBStar
              (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
              (predictionIndexSet i j)
              (predictionBStarPow
                (predictionJMatrix row N (signB row N) flow.Φ s Z)
                (predictionIndexSet i j) (n - 1)
                (fun p => m2ForceVI α N i Z p + m2ForceVJ α N j Z p)) k) := by
          rw [predictionRowMean_const_mul]
      _ = predictionRowMean (predictionIndexSet i j)
            (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) +
          C0 * (tailI Z + tailJ Z) := by
          rw [hsplit, predictionRowMean_add]
  -- integrability of the row mean of `m2VerrNoIJ` and of `VerrNoJ`
  have hm2row_int : Integrable (fun Z : Config N =>
      predictionRowMean (predictionIndexSet i j)
        (fun k => m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k)) (productLaw f s N) := by
    have hkint : ∀ k ∈ predictionIndexSet i j, Integrable (fun Z : Config N =>
        m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k) (productLaw f s N) :=
      fun k hk => m2VerrNoIJ_integrable (n := n) hbase hframe hχ hrow hα hα2
        hs hN i j C0 hij k hk
    have hsum := integrable_finset_sum' (predictionIndexSet i j) hkint
    simpa [predictionRowMean] using hsum.const_mul (1 / (N : ℝ))
  have hvjrow_int : Integrable (fun Z : Config N =>
      predictionRowMean (predictionIndexSet i j)
        (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k))
      (productLaw f s N) :=
    m2_integrable_rowMean_VerrNoJ hbase hframe hχ hrow hα hα2 hs hN i j C0
  -- integral comparison
  have hA_le :
      (∫ Z : Config N, predictionRowMean (predictionIndexSet i j)
          (fun k => m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k)
        ∂(productLaw f s N)) ≤
      (∫ Z : Config N, predictionRowMean (predictionIndexSet i j)
          (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
        ∂(productLaw f s N)) +
        C0 * ((∫ Z : Config N, tailI Z ∂(productLaw f s N)) +
          (∫ Z : Config N, tailJ Z ∂(productLaw f s N))) := by
    have hCint : Integrable (fun Z : Config N => C0 * (tailI Z + tailJ Z))
        (productLaw f s N) := (hTin.add hTjn).const_mul C0
    calc (∫ Z : Config N, predictionRowMean (predictionIndexSet i j)
            (fun k => m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k)
          ∂(productLaw f s N))
        ≤ ∫ Z : Config N,
            (predictionRowMean (predictionIndexSet i j)
              (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) +
              C0 * (tailI Z + tailJ Z))
            ∂(productLaw f s N) :=
          integral_mono hm2row_int (hvjrow_int.add hCint) hrowMean_le
      _ = (∫ Z : Config N, predictionRowMean (predictionIndexSet i j)
            (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
          ∂(productLaw f s N)) +
          ∫ Z : Config N, C0 * (tailI Z + tailJ Z) ∂(productLaw f s N) :=
          integral_add hvjrow_int hCint
      _ = (∫ Z : Config N, predictionRowMean (predictionIndexSet i j)
            (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
          ∂(productLaw f s N)) +
          C0 * ∫ Z : Config N, (tailI Z + tailJ Z) ∂(productLaw f s N) := by
          rw [integral_const_mul]
      _ = _ := by
          rw [integral_add hTin hTjn]
  -- bounds on the tail integrals
  have hTi_final : (∫ Z : Config N, tailI Z ∂(productLaw f s N)) ≤
      Ct * (N : ℝ) ^ η1 * Tt := by
    calc (∫ Z : Config N, tailI Z ∂(productLaw f s N))
        ≤ Ct * (N : ℝ) ^ η1 * (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) := hTib
      _ = Ct * (N : ℝ) ^ η1 * ((N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ)) := by
          ring
      _ ≤ Ct * (N : ℝ) ^ η1 * ((signH row N) ^ 2 * (signBPrime row N) ^ (1 + (row.d : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (m2_forceTerm_le_target row hrow hN) ?_
          exact mul_nonneg hCt0 (Real.rpow_nonneg hNpos.le _)
      _ ≤ Ct * (N : ℝ) ^ η1 * Tt := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCt0 (Real.rpow_nonneg hNpos.le _))
          dsimp [Tt]
          have h1 : 0 ≤ (signH row N) ^ 4 * (signB row N) ^ (1 + (row.d : ℝ)) :=
            mul_nonneg (pow_nonneg hh0 4) (Real.rpow_nonneg (signB_pos' row hN).le _)
          have h2 : 0 ≤ (N : ℝ)⁻¹ := by positivity
          linarith
  have hTj_final : (∫ Z : Config N, tailJ Z ∂(productLaw f s N)) ≤
      Ct * (N : ℝ) ^ η1 * Tt := by
    calc (∫ Z : Config N, tailJ Z ∂(productLaw f s N))
        ≤ Ct * (N : ℝ) ^ η1 * (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) := hTjb
      _ = Ct * (N : ℝ) ^ η1 * ((N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ)) := by
          ring
      _ ≤ Ct * (N : ℝ) ^ η1 * ((signH row N) ^ 2 * (signBPrime row N) ^ (1 + (row.d : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (m2_forceTerm_le_target row hrow hN) ?_
          exact mul_nonneg hCt0 (Real.rpow_nonneg hNpos.le _)
      _ ≤ Ct * (N : ℝ) ^ η1 * Tt := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCt0 (Real.rpow_nonneg hNpos.le _))
          dsimp [Tt]
          have h1 : 0 ≤ (signH row N) ^ 4 * (signB row N) ^ (1 + (row.d : ℝ)) :=
            mul_nonneg (pow_nonneg hh0 4) (Real.rpow_nonneg (signB_pos' row hN).le _)
          have h2 : 0 ≤ (N : ℝ)⁻¹ := by positivity
          linarith
  -- the weighted `m2VerrNoIJ` row bound
  have hBound_m2 : (signH row N) ^ 2 *
      (∫ Z : Config N, predictionRowMean (predictionIndexSet i j)
          (fun k => m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k)
        ∂(productLaw f s N)) ≤
      K * (N : ℝ) ^ η1 * Tt := by
    have hsq1 : (signH row N) ^ 2 ≤ 1 := by
      have := pow_le_one₀ hh0 hh1 (n := 2)
      simpa using this
    have hsq0 : (0 : ℝ) ≤ (signH row N) ^ 2 := sq_nonneg _
    have h1 : (signH row N) ^ 2 *
        (∫ Z : Config N, predictionRowMean (predictionIndexSet i j)
            (fun k => m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k)
          ∂(productLaw f s N)) ≤
        (signH row N) ^ 2 *
          ((∫ Z : Config N, predictionRowMean (predictionIndexSet i j)
              (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
            ∂(productLaw f s N)) +
            C0 * ((∫ Z : Config N, tailI Z ∂(productLaw f s N)) +
              (∫ Z : Config N, tailJ Z ∂(productLaw f s N)))) :=
      mul_le_mul_of_nonneg_left hA_le hsq0
    have hR := hRN s hs i j hij
    have h2 : (signH row N) ^ 2 *
        ((∫ Z : Config N, predictionRowMean (predictionIndexSet i j)
            (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
          ∂(productLaw f s N)) +
          C0 * ((∫ Z : Config N, tailI Z ∂(productLaw f s N)) +
            (∫ Z : Config N, tailJ Z ∂(productLaw f s N)))) =
        (signH row N) ^ 2 *
          (∫ Z : Config N, predictionRowMean (predictionIndexSet i j)
            (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
          ∂(productLaw f s N)) +
        (signH row N) ^ 2 * C0 *
          ((∫ Z : Config N, tailI Z ∂(productLaw f s N)) +
            (∫ Z : Config N, tailJ Z ∂(productLaw f s N))) := by ring
    have h3 : (signH row N) ^ 2 * C0 *
        ((∫ Z : Config N, tailI Z ∂(productLaw f s N)) +
          (∫ Z : Config N, tailJ Z ∂(productLaw f s N))) ≤
        C0 * (Ct * (N : ℝ) ^ η1 * Tt + Ct * (N : ℝ) ^ η1 * Tt) := by
      have hsum_nn : 0 ≤ (∫ Z : Config N, tailI Z ∂(productLaw f s N)) +
          (∫ Z : Config N, tailJ Z ∂(productLaw f s N)) := add_nonneg hTinn hTjnn
      have hle1 : (signH row N) ^ 2 * C0 *
          ((∫ Z : Config N, tailI Z ∂(productLaw f s N)) +
            (∫ Z : Config N, tailJ Z ∂(productLaw f s N))) ≤
          C0 * ((∫ Z : Config N, tailI Z ∂(productLaw f s N)) +
            (∫ Z : Config N, tailJ Z ∂(productLaw f s N))) := by
        have h4 : (signH row N) ^ 2 * C0 ≤ C0 := by
          have := mul_le_mul_of_nonneg_right hsq1 hC0
          simpa [one_mul] using this
        exact mul_le_mul_of_nonneg_right h4 hsum_nn
      have hle2 : C0 * ((∫ Z : Config N, tailI Z ∂(productLaw f s N)) +
            (∫ Z : Config N, tailJ Z ∂(productLaw f s N))) ≤
          C0 * (Ct * (N : ℝ) ^ η1 * Tt + Ct * (N : ℝ) ^ η1 * Tt) :=
        mul_le_mul_of_nonneg_left (add_le_add hTi_final hTj_final) hC0
      exact le_trans hle1 hle2
    calc (signH row N) ^ 2 *
          (∫ Z : Config N, predictionRowMean (predictionIndexSet i j)
            (fun k => m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k)
          ∂(productLaw f s N))
        ≤ (signH row N) ^ 2 *
          (∫ Z : Config N, predictionRowMean (predictionIndexSet i j)
            (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
          ∂(productLaw f s N)) +
          (signH row N) ^ 2 * C0 *
            ((∫ Z : Config N, tailI Z ∂(productLaw f s N)) +
              (∫ Z : Config N, tailJ Z ∂(productLaw f s N))) := by
          rw [← h2]; exact h1
      _ ≤ ((n : ℝ) + C0) * Cr * (N : ℝ) ^ η1 * Tt +
            C0 * (Ct * (N : ℝ) ^ η1 * Tt + Ct * (N : ℝ) ^ η1 * Tt) :=
          add_le_add hR h3
      _ = K * (N : ℝ) ^ η1 * Tt := by
          dsimp [K]
          ring
  -- final assembly
  have hF1b : (∫ Z : Config N, F1 Z ∂(productLaw f s N)) ≤
      Cw * K * (N : ℝ) ^ η * Tt := by
    have hle := hWN s hs i j hij
    have hstep : Cw * (N : ℝ) ^ η1 *
        ((signH row N) ^ 2 *
          (∫ Z : Config N, predictionRowMean (predictionIndexSet i j)
            (fun k => m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k)
          ∂(productLaw f s N))) ≤
        Cw * (N : ℝ) ^ η1 * (K * (N : ℝ) ^ η1 * Tt) :=
      mul_le_mul_of_nonneg_left hBound_m2
        (mul_nonneg hCw0 (Real.rpow_nonneg hNpos.le _))
    have hpow : (N : ℝ) ^ η1 * (N : ℝ) ^ η1 = (N : ℝ) ^ η := by
      rw [← Real.rpow_add hNpos]
      congr 1
      dsimp [η1]
      ring
    have hEq : Cw * (N : ℝ) ^ η1 * (K * (N : ℝ) ^ η1 * Tt) =
        Cw * K * (N : ℝ) ^ η * Tt := by
      calc Cw * (N : ℝ) ^ η1 * (K * (N : ℝ) ^ η1 * Tt)
          = Cw * K * ((N : ℝ) ^ η1 * (N : ℝ) ^ η1) * Tt := by ring
        _ = Cw * K * (N : ℝ) ^ η * Tt := by rw [hpow]
    calc (∫ Z : Config N, F1 Z ∂(productLaw f s N))
        ≤ Cw * (N : ℝ) ^ η1 * (signH row N) ^ 2 *
            (∫ Z : Config N, predictionRowMean (predictionIndexSet i j)
              (fun k => m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k)
              ∂(productLaw f s N)) := hle
      _ = Cw * (N : ℝ) ^ η1 *
            ((signH row N) ^ 2 *
              (∫ Z : Config N, predictionRowMean (predictionIndexSet i j)
                (fun k => m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k)
              ∂(productLaw f s N))) := by ring
      _ ≤ Cw * (N : ℝ) ^ η1 * (K * (N : ℝ) ^ η1 * Tt) := hstep
      _ = Cw * K * (N : ℝ) ^ η * Tt := hEq
  have hF2b : (∫ Z : Config N, F2 Z ∂(productLaw f s N)) ≤
      Ci * (N : ℝ) ^ η * Tt := by
    have hle := (hIN s hs i j hij).2
    have hstep1 : Ci * (N : ℝ) ^ η1 * (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) ≤
        Ci * (N : ℝ) ^ η1 * Tt := by
      calc Ci * (N : ℝ) ^ η1 * (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ)
          = Ci * (N : ℝ) ^ η1 * ((N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ)) := by
            ring
        _ ≤ Ci * (N : ℝ) ^ η1 * ((signH row N) ^ 2 * (signBPrime row N) ^ (1 + (row.d : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (m2_forceTerm_le_target row hrow hN) ?_
            exact mul_nonneg hCi0 (Real.rpow_nonneg hNpos.le _)
        _ ≤ Ci * (N : ℝ) ^ η1 * Tt := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCi0 (Real.rpow_nonneg hNpos.le _))
            dsimp [Tt]
            have h1 : 0 ≤ (signH row N) ^ 4 * (signB row N) ^ (1 + (row.d : ℝ)) :=
              mul_nonneg (pow_nonneg hh0 4) (Real.rpow_nonneg (signB_pos' row hN).le _)
            have h2 : 0 ≤ (N : ℝ)⁻¹ := by positivity
            linarith
    have hNle : (N : ℝ) ^ η1 ≤ (N : ℝ) ^ η :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hη1le
    have hstep2 : Ci * (N : ℝ) ^ η1 * Tt ≤ Ci * (N : ℝ) ^ η * Tt := by
      have h1 := mul_le_mul_of_nonneg_left hNle hCi0
      have h2 : Ci * (N : ℝ) ^ η1 * Tt ≤ Ci * (N : ℝ) ^ η * Tt := by
        calc Ci * (N : ℝ) ^ η1 * Tt = (Ci * (N : ℝ) ^ η1) * Tt := by ring
          _ ≤ (Ci * (N : ℝ) ^ η) * Tt := mul_le_mul_of_nonneg_right h1 hTt0
          _ = Ci * (N : ℝ) ^ η * Tt := by ring
      exact h2
    calc (∫ Z : Config N, F2 Z ∂(productLaw f s N))
        ≤ Ci * (N : ℝ) ^ η1 * (N : ℝ) ^ (predictionA1 row + predictionKappa) / (N : ℝ) :=
          hle
      _ ≤ Ci * (N : ℝ) ^ η1 * Tt := hstep1
      _ ≤ Ci * (N : ℝ) ^ η * Tt := hstep2
  refine ⟨hsoft_int, ?_⟩
  have hsplit : (∫ Z : Config N, softJ Z ∂(productLaw f s N)) ≤
      (∫ Z : Config N, F1 Z ∂(productLaw f s N)) +
        (∫ Z : Config N, F2 Z ∂(productLaw f s N)) := by
    calc (∫ Z : Config N, softJ Z ∂(productLaw f s N))
        ≤ ∫ Z : Config N, (F1 Z + F2 Z) ∂(productLaw f s N) :=
          integral_mono hsoft_int hdom_int hpoint_le
      _ = (∫ Z : Config N, F1 Z ∂(productLaw f s N)) +
            (∫ Z : Config N, F2 Z ∂(productLaw f s N)) :=
          integral_add hF1_int hF2_int
  calc (∫ Z : Config N, softJ Z ∂(productLaw f s N))
      ≤ (∫ Z : Config N, F1 Z ∂(productLaw f s N)) +
          (∫ Z : Config N, F2 Z ∂(productLaw f s N)) := hsplit
    _ ≤ Cw * K * (N : ℝ) ^ η * Tt + Ci * (N : ℝ) ^ η * Tt :=
        add_le_add hF1b hF2b
    _ = (Cw * K + Ci) * (N : ℝ) ^ η * Tt := by ring

end RieszChaos.ProofsB.S11M6
