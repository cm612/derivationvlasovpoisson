module

public import RieszChaos.ProofsB.S9.MicJSpatialShellAux
public import RieszChaos.ProofsB.S9.MicJSpatialIntegrate
public import RieszChaos.ProofsB.ShlM2
public import RieszChaos.ProofsB.N2.N2Scales
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# S9 spatial shell bound

Assembly of `RieszChaos.MicJSpatialShellBound` from the fixed-offset shell
estimate of `MicJSpatialShellAux.lean`, the one-variable integral bounds of
`MicJSpatialIntegrate.lean`, and the weighted shell estimate
`RieszChaos.ProofsB.shl_M2_weighted`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Constants of `shl_M2_weighted` for a fixed sign row. -/
lemma micJ_shl_constants
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hα : IsRieszExponent α)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∃ h0 Cw : ℝ, 0 < h0 ∧ 0 ≤ Cw ∧
      ∀ r : ℝ, 0 < r → r ≤ h0 →
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u : ℝ, 0 ≤ u → u ≤ h0 →
          ∀ (ζ : Pos) (zi : Phase),
            ∫⁻ zj : Phase, ENNReal.ofReal
              (Set.indicator
                {zj : Phase | ‖position (flow.Φ (s + u) s zi) -
                    position (flow.Φ (s + u) s zj)‖ ≤ 2 * r}
                (fun zj => ‖rieszKernel α (position zj - ζ)‖) zj)
              ∂(vlasovMeasure f s) ≤
            ENNReal.ofReal (Cw * r ^ 3 * (r + u) ^ (-2 + (row.d : ℝ))) := by
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hdhalf : (row.d : ℝ) < 1 / 2 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hα1 : 1 < α := hα.1
  have hα2 : α ≤ 2 := by linarith
  obtain ⟨h0, hh0pos, Cw, hCw0, hshl0⟩ :=
    RieszChaos.ProofsB.shl_M2_weighted (χ := fun _ => (0 : ℝ))
      (d := (row.d : ℝ)) hα1 hα2 hd0 hd2 hdhalf hbase hframe
  refine ⟨h0, Cw, hh0pos, hCw0, ?_⟩
  intro r hr0 hrh0 s hs u hu0 huh0 ζ zi
  exact hshl0 r h0 s u hr0 hrh0 hh0pos le_rfl hs hu0 huh0 ζ zi

/-- Integrate the fixed-offset bound over the offset `u`. -/
lemma micJ_spatial_integral_bound
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hα : IsRieszExponent α)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) (ζ : Pos)
    {h0 Cw : ℝ} (hh0pos : 0 < h0) (hCw0 : 0 ≤ Cw)
    (hshl : ∀ r : ℝ, 0 < r → r ≤ h0 →
      ∀ s' ∈ Set.Icc (0 : ℝ) T, ∀ u : ℝ, 0 ≤ u → u ≤ h0 →
        ∀ (ζ' : Pos) (zi : Phase),
          ∫⁻ zj : Phase, ENNReal.ofReal
            (Set.indicator
              {zj : Phase | ‖position (flow.Φ (s' + u) s' zi) -
                  position (flow.Φ (s' + u) s' zj)‖ ≤ 2 * r}
              (fun zj => ‖rieszKernel α (position zj - ζ')‖) zj)
            ∂(vlasovMeasure f s') ≤
          ENNReal.ofReal (Cw * r ^ 3 * (r + u) ^ (-2 + (row.d : ℝ))))
    {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) (hRh0 : R ≤ h0)
    (hlR : lval ≤ R) (hhR : signH row N ≤ R)
    (Kr : ℝ) (hKr0 : 0 ≤ Kr)
    (hKint : Integrable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖)
      (vlasovMeasure f s))
    (hKbound : ∫ z' : Phase, ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s) ≤ Kr)
    {B : ℝ} (_hB_nn : 0 ≤ B)
    (hBbound : ∀ c : ℝ, lval ≤ c →
      c ^ (row.d : ℝ) *
        (∫ u in (0 : ℝ)..(signH row N), u * (c + u) ^ (-2 + (row.d : ℝ))) ≤ B) :
    ∫ u in (0 : ℝ)..(signH row N),
      u * (∫ z' : Phase,
        predictionM row N lval
          (position (independentRel flow.Φ s u z z'))
          (velocity (independentRel flow.Φ s u z z')) *
        ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s))
      ≤ (2 * Cw + 16 * Cw * (RieszChaos.N2.shellJ (R / 2) lval : ℝ)) * B +
        (1 + R ^ (-3 + (row.d : ℝ))) * Kr * (signH row N) ^ 2 / 2 := by
  have hhsign_pos : 0 < signH row N := signH_pos' row hN
  have hhsign : 0 ≤ signH row N := hhsign_pos.le
  have hrow_dhalf : (row.d : ℝ) < 1 / 2 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  let J : ℕ := RieszChaos.N2.shellJ (R / 2) lval
  let r : ℕ → ℝ := fun j => RieszChaos.N2.shellA (R / 2) j
  let Ctail : ℝ := 1 + R ^ (-3 + (row.d : ℝ))
  let Afun : ℝ → ℝ := fun u =>
    ∫ z' : Phase,
      predictionM row N lval
        (position (independentRel flow.Φ s u z z'))
        (velocity (independentRel flow.Φ s u z z')) *
      ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)
  let fIn : ℝ → ℝ := fun u =>
    2 * Cw * lval ^ (row.d : ℝ) * (lval + u) ^ (-2 + (row.d : ℝ))
  let fSh : ℕ → ℝ → ℝ := fun j u =>
    16 * Cw * (r j) ^ (row.d : ℝ) * (r j + u) ^ (-2 + (row.d : ℝ))
  let fTail : ℝ → ℝ := fun _ => Ctail * Kr
  let F : ℝ → ℝ := fun u =>
    fIn u + (∑ j ∈ Finset.range J, fSh j u) + fTail u
  have hinner : ∀ u : ℝ, 0 ≤ u → u ≤ R → Afun u ≤ F u := by
    intro u hu0 huR
    have h := micJ_spatial_inner_le hbase flow hframe hα hrow hN hlval hs z ζ
      hh0pos hCw0 hshl hR0 hR1 hRh0 hlR Kr hKr0 hKint hKbound hu0 huR
    simpa [Afun, F, fIn, fSh, fTail, r, J, Ctail] using h
  have hAfun_nn : ∀ u : ℝ, 0 ≤ Afun u := fun u =>
    integral_nonneg fun z' => mul_nonneg (predictionM_nonneg row hN hlpos _ _) (norm_nonneg _)
  -- termwise interval integrability
  have hr_pos : ∀ j, 0 < r j := fun j => RieszChaos.N2.shellA_pos (div_pos hR0 (by norm_num)) j
  have hcont_c : ∀ c : ℝ, 0 < c →
      ContinuousOn (fun u : ℝ => u * (c + u) ^ (-2 + (row.d : ℝ)))
        (Set.Icc (0 : ℝ) (signH row N)) := by
    intro c hc
    refine continuousOn_id.mul ?_
    have hsum : ContinuousOn (fun u : ℝ => c + u) (Set.Icc (0 : ℝ) (signH row N)) :=
      continuousOn_const.add continuousOn_id
    exact hsum.rpow_const (fun u hu => Or.inl (ne_of_gt (by linarith [hu.1, hc])))
  have hIn_int : IntervalIntegrable (fun u : ℝ => u * fIn u) volume 0 (signH row N) := by
    have heq : (fun u : ℝ => u * fIn u) =
        fun u => (2 * Cw * lval ^ (row.d : ℝ)) *
          (u * (lval + u) ^ (-2 + (row.d : ℝ))) := by
      funext u; dsimp [fIn]; ring
    rw [heq]
    exact ((hcont_c lval hlpos).const_mul _).intervalIntegrable_of_Icc hhsign
  have hSh_int : ∀ j : ℕ,
      IntervalIntegrable (fun u : ℝ => u * fSh j u) volume 0 (signH row N) := by
    intro j
    have heq : (fun u : ℝ => u * fSh j u) =
        fun u => (16 * Cw * (r j) ^ (row.d : ℝ)) *
          (u * (r j + u) ^ (-2 + (row.d : ℝ))) := by
      funext u; dsimp [fSh]; ring
    rw [heq]
    exact ((hcont_c (r j) (hr_pos j)).const_mul _).intervalIntegrable_of_Icc hhsign
  have hTail_int : IntervalIntegrable (fun u : ℝ => u * fTail u) volume 0 (signH row N) := by
    have heq : (fun u : ℝ => u * fTail u) = fun u => (Ctail * Kr) * u := by
      funext u; dsimp [fTail]; ring
    rw [heq]
    exact (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hFmul : (fun u : ℝ => u * F u) =
      fun u => ((u * fIn u) + (∑ j ∈ Finset.range J, u * fSh j u)) +
        u * fTail u := by
    funext u
    dsimp [F]
    rw [mul_add, mul_add, Finset.mul_sum]
  have hsum_int : IntervalIntegrable
      (fun u : ℝ => ∑ j ∈ Finset.range J, u * fSh j u) volume 0 (signH row N) := by
    have h := IntervalIntegrable.sum (Finset.range J) (fun j _ => hSh_int j)
    have hfun : (∑ j ∈ Finset.range J, fun u : ℝ => u * fSh j u) =
        fun u : ℝ => ∑ j ∈ Finset.range J, u * fSh j u := by
      funext u
      simp
    rwa [hfun] at h
  have hF_int : IntervalIntegrable (fun u : ℝ => u * F u) volume 0 (signH row N) := by
    rw [hFmul]
    exact (hIn_int.add hsum_int).add hTail_int
  have hF_int_Ioc : Integrable (fun u : ℝ => u * F u)
      (volume.restrict (Set.Ioc (0 : ℝ) (signH row N))) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hhsign).mp hF_int
  -- pointwise bound on `(0, h]`
  have hpoint_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) (signH row N))),
      ENNReal.ofReal (u * Afun u) ≤ ENNReal.ofReal (u * F u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have huI : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨le_of_lt hu.1, hu.2⟩
    have hAu := hinner u huI.1 (le_trans huI.2 hhR)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hAu huI.1)
  have hF_ae_nn : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) (signH row N))),
      0 ≤ u * F u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have huI : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨le_of_lt hu.1, hu.2⟩
    have hAu := hinner u huI.1 (le_trans huI.2 hhR)
    exact mul_nonneg huI.1 (le_trans (hAfun_nn u) hAu)
  have hlin_le : ENNReal.ofReal
      (∫ u in (0 : ℝ)..(signH row N), u * Afun u) ≤
      ENNReal.ofReal (∫ u in (0 : ℝ)..(signH row N), u * F u) := by
    have hRHS_eq : ∫ u in (0 : ℝ)..(signH row N), u * F u =
        ∫ u : ℝ, u * F u ∂(volume.restrict (Set.Ioc (0 : ℝ) (signH row N))) :=
      intervalIntegral.integral_of_le hhsign
    have hLHS_eq : ∫ u in (0 : ℝ)..(signH row N), u * Afun u =
        ∫ u : ℝ, u * Afun u ∂(volume.restrict (Set.Ioc (0 : ℝ) (signH row N))) :=
      intervalIntegral.integral_of_le hhsign
    have hlin_eq : ENNReal.ofReal
        (∫ u : ℝ, u * F u ∂(volume.restrict (Set.Ioc (0 : ℝ) (signH row N)))) =
        ∫⁻ u : ℝ, ENNReal.ofReal (u * F u)
          ∂(volume.restrict (Set.Ioc (0 : ℝ) (signH row N))) :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hF_int_Ioc hF_ae_nn
    rw [hLHS_eq, hRHS_eq]
    calc ENNReal.ofReal
          (∫ u : ℝ, u * Afun u ∂(volume.restrict (Set.Ioc (0 : ℝ) (signH row N))))
        ≤ ∫⁻ u : ℝ, ENNReal.ofReal (u * Afun u)
            ∂(volume.restrict (Set.Ioc (0 : ℝ) (signH row N))) := by
          refine micJ_ofReal_integral_le_lintegral_nonneg_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact mul_nonneg (le_of_lt hu.1) (hAfun_nn u)
      _ ≤ ∫⁻ u : ℝ, ENNReal.ofReal (u * F u)
            ∂(volume.restrict (Set.Ioc (0 : ℝ) (signH row N))) := by
          refine MeasureTheory.lintegral_mono_ae ?_
          filter_upwards [hpoint_ae] with u hu
          exact hu
      _ = ENNReal.ofReal
            (∫ u : ℝ, u * F u ∂(volume.restrict (Set.Ioc (0 : ℝ) (signH row N)))) := hlin_eq.symm
  -- evaluate the integrated majorant
  have hIntF : ∫ u in (0 : ℝ)..(signH row N), u * F u =
      (2 * Cw * lval ^ (row.d : ℝ)) *
          (∫ u in (0 : ℝ)..(signH row N), u * (lval + u) ^ (-2 + (row.d : ℝ))) +
        (∑ j ∈ Finset.range J,
          (16 * Cw * (r j) ^ (row.d : ℝ)) *
            (∫ u in (0 : ℝ)..(signH row N), u * (r j + u) ^ (-2 + (row.d : ℝ)))) +
        (Ctail * Kr) * ((signH row N) ^ 2 / 2) := by
    rw [hFmul]
    rw [intervalIntegral.integral_add (hIn_int.add hsum_int) hTail_int]
    rw [intervalIntegral.integral_add hIn_int hsum_int]
    rw [intervalIntegral.integral_finsetSum (fun j _ => hSh_int j)]
    have h1 : ∫ u in (0 : ℝ)..(signH row N), u * fIn u =
        (2 * Cw * lval ^ (row.d : ℝ)) *
          (∫ u in (0 : ℝ)..(signH row N), u * (lval + u) ^ (-2 + (row.d : ℝ))) := by
      have heq : (fun u : ℝ => u * fIn u) =
          fun u => (2 * Cw * lval ^ (row.d : ℝ)) *
            (u * (lval + u) ^ (-2 + (row.d : ℝ))) := by
        funext u; dsimp [fIn]; ring
      rw [heq, intervalIntegral.integral_const_mul]
    have h2 : (∑ j ∈ Finset.range J,
          ∫ u in (0 : ℝ)..(signH row N), u * fSh j u) =
        ∑ j ∈ Finset.range J,
          (16 * Cw * (r j) ^ (row.d : ℝ)) *
            (∫ u in (0 : ℝ)..(signH row N), u * (r j + u) ^ (-2 + (row.d : ℝ))) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      have heq : (fun u : ℝ => u * fSh j u) =
          fun u => (16 * Cw * (r j) ^ (row.d : ℝ)) *
            (u * (r j + u) ^ (-2 + (row.d : ℝ))) := by
        funext u; dsimp [fSh]; ring
      rw [heq, intervalIntegral.integral_const_mul]
    have h3 : ∫ u in (0 : ℝ)..(signH row N), u * fTail u =
        (Ctail * Kr) * ((signH row N) ^ 2 / 2) := by
      have heq : (fun u : ℝ => u * fTail u) = fun u => (Ctail * Kr) * u := by
        funext u; dsimp [fTail]; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_id]
      ring
    rw [h1, h2, h3]
  have hIn_bound : (2 * Cw * lval ^ (row.d : ℝ)) *
      (∫ u in (0 : ℝ)..(signH row N), u * (lval + u) ^ (-2 + (row.d : ℝ))) ≤
      2 * Cw * B := by
    have hb := hBbound lval (le_refl lval)
    have hmul := mul_le_mul_of_nonneg_left hb (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hCw0)
    calc (2 * Cw * lval ^ (row.d : ℝ)) *
          (∫ u in (0 : ℝ)..(signH row N), u * (lval + u) ^ (-2 + (row.d : ℝ)))
        = 2 * Cw *
            (lval ^ (row.d : ℝ) *
              (∫ u in (0 : ℝ)..(signH row N), u * (lval + u) ^ (-2 + (row.d : ℝ)))) := by ring
      _ ≤ 2 * Cw * B := hmul
  have hSh_bound : (∑ j ∈ Finset.range J,
        (16 * Cw * (r j) ^ (row.d : ℝ)) *
          (∫ u in (0 : ℝ)..(signH row N), u * (r j + u) ^ (-2 + (row.d : ℝ)))) ≤
      (J : ℝ) * (16 * Cw * B) := by
    have hJmin : ∀ j, j < J → lval < r j := fun j hj =>
      RieszChaos.N2.shellJ_min (B := R / 2) (c := lval)
        (by positivity) hlpos hj
    have hsum_le : (∑ j ∈ Finset.range J,
          (16 * Cw * (r j) ^ (row.d : ℝ)) *
            (∫ u in (0 : ℝ)..(signH row N), u * (r j + u) ^ (-2 + (row.d : ℝ)))) ≤
        ∑ j ∈ Finset.range J, (16 * Cw * B) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have hb := hBbound (r j) (le_of_lt (hJmin j (Finset.mem_range.mp hj)))
      have hmul := mul_le_mul_of_nonneg_left hb (mul_nonneg (show (0 : ℝ) ≤ 16 by norm_num) hCw0)
      calc (16 * Cw * (r j) ^ (row.d : ℝ)) *
            (∫ u in (0 : ℝ)..(signH row N), u * (r j + u) ^ (-2 + (row.d : ℝ)))
          = 16 * Cw *
              ((r j) ^ (row.d : ℝ) *
                (∫ u in (0 : ℝ)..(signH row N), u * (r j + u) ^ (-2 + (row.d : ℝ)))) := by ring
        _ ≤ 16 * Cw * B := hmul
    have hconst : (∑ j ∈ Finset.range J, (16 * Cw * B)) = (J : ℝ) * (16 * Cw * B) := by
      rw [Finset.sum_const, Finset.card_range]
      simp [nsmul_eq_mul]
    exact hsum_le.trans_eq hconst
  have hintF_le : ∫ u in (0 : ℝ)..(signH row N), u * F u ≤
      (2 * Cw + 16 * Cw * (RieszChaos.N2.shellJ (R / 2) lval : ℝ)) * B +
        (1 + R ^ (-3 + (row.d : ℝ))) * Kr * (signH row N) ^ 2 / 2 := by
    rw [hIntF]
    have hsum : (2 * Cw * lval ^ (row.d : ℝ)) *
          (∫ u in (0 : ℝ)..(signH row N), u * (lval + u) ^ (-2 + (row.d : ℝ))) +
        (∑ j ∈ Finset.range J,
          (16 * Cw * (r j) ^ (row.d : ℝ)) *
            (∫ u in (0 : ℝ)..(signH row N), u * (r j + u) ^ (-2 + (row.d : ℝ)))) +
        (Ctail * Kr) * ((signH row N) ^ 2 / 2)
        ≤ 2 * Cw * B + (J : ℝ) * (16 * Cw * B) +
          (Ctail * Kr) * ((signH row N) ^ 2 / 2) :=
      add_le_add (add_le_add hIn_bound hSh_bound) le_rfl
    have hJeq : J = RieszChaos.N2.shellJ (R / 2) lval := rfl
    calc (2 * Cw * lval ^ (row.d : ℝ)) *
            (∫ u in (0 : ℝ)..(signH row N), u * (lval + u) ^ (-2 + (row.d : ℝ))) +
          (∑ j ∈ Finset.range J,
            (16 * Cw * (r j) ^ (row.d : ℝ)) *
              (∫ u in (0 : ℝ)..(signH row N), u * (r j + u) ^ (-2 + (row.d : ℝ)))) +
          (Ctail * Kr) * ((signH row N) ^ 2 / 2)
        ≤ 2 * Cw * B + (J : ℝ) * (16 * Cw * B) +
            (Ctail * Kr) * ((signH row N) ^ 2 / 2) := hsum
      _ = (2 * Cw + 16 * Cw * (RieszChaos.N2.shellJ (R / 2) lval : ℝ)) * B +
            (1 + R ^ (-3 + (row.d : ℝ))) * Kr * (signH row N) ^ 2 / 2 := by
          rw [← hJeq]
          dsimp [Ctail]
          ring
  have hRHS_nn : 0 ≤ ∫ u in (0 : ℝ)..(signH row N), u * F u := by
    refine intervalIntegral.integral_nonneg hhsign ?_
    intro u hu
    have hAu := hinner u hu.1 (le_trans hu.2 hhR)
    exact mul_nonneg hu.1 (le_trans (hAfun_nn u) hAu)
  have hreal_le : ∫ u in (0 : ℝ)..(signH row N), u * Afun u ≤
      ∫ u in (0 : ℝ)..(signH row N), u * F u :=
    (ENNReal.ofReal_le_ofReal_iff hRHS_nn).mp hlin_le
  calc ∫ u in (0 : ℝ)..(signH row N),
        u * (∫ z' : Phase,
          predictionM row N lval
            (position (independentRel flow.Φ s u z z'))
            (velocity (independentRel flow.Φ s u z z')) *
          ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s))
      = ∫ u in (0 : ℝ)..(signH row N), u * Afun u := rfl
    _ ≤ ∫ u in (0 : ℝ)..(signH row N), u * F u := hreal_le
    _ ≤ (2 * Cw + 16 * Cw * (RieszChaos.N2.shellJ (R / 2) lval : ℝ)) * B +
          (1 + R ^ (-3 + (row.d : ℝ))) * Kr * (signH row N) ^ 2 / 2 := hintF_le

end RieszChaos
