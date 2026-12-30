module

public import RieszChaos.ProofsB.S9.Velocity.MicJVelShellForce
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# S9 velocity shell: the per-shell estimate

The per-shell bound for the `k`-th dyadic velocity shell, assembled from
the two force bounds and the minimum-integral split.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

set_option maxHeartbeats 790000 in
/-- **Per-shell estimate.** Under the coordinate-change and `eq:weighted`
inputs, for every dyadic velocity shell `k` with `θ_l ≤ U_k` the offset
integral of the `k`-th shell term is at most
`C_shell * c_k^{2d} * U_k^{(1-2d)/(2-d)}`. -/
lemma micJVel_shell_term_bound
    (flow : IndependentVlasovFlow α T f)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα1 : 1 < α) (hα3 : α < 3)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    {Cv : ℝ} (hCv0 : 0 ≤ Cv) {u₀ : ℝ} (hu0pos : 0 < u₀)
    (hcoord : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u ∈ Set.Icc (0 : ℝ) u₀,
      ∀ z ζ, ∀ b R : ℝ, 0 < b → b ≤ 1 / 4 → 0 < R →
        ∫ z' : Phase,
          (if ‖position (independentRel flow.Φ s u z z')‖ ≤ b ∧
              ‖velocity (independentRel flow.Φ s u z z')‖ ≤ R
            then (1 : ℝ) else 0) *
            ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)
          ≤ Cv * R ^ 3 * b ^ (1 + (row.d : ℝ)))
    {Cw : ℝ} (hCw0 : 0 ≤ Cw) {h0w : ℝ} (hh0wpos : 0 < h0w)
    (hweighted : ∀ r h s u : ℝ, 0 < r → r ≤ h → 0 < h → h ≤ h0w →
      s ∈ Set.Icc (0 : ℝ) T → 0 ≤ u → u ≤ h → ∀ (ζ : Pos) (zi : Phase),
        ∫⁻ zj : Phase, ENNReal.ofReal
            (Set.indicator {zj : Phase |
                ‖position (flow.Φ (s + u) s zi) - position (flow.Φ (s + u) s zj)‖ ≤ 2 * r}
              (fun zj => ‖rieszKernel α (position zj - ζ)‖) zj)
          ∂(vlasovMeasure f s)
          ≤ ENNReal.ofReal (Cw * r ^ 3 * (r + u) ^ (-2 + (row.d : ℝ))))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) (ζ : Pos) (k : ℕ)
    (hu0h : signH row N ≤ u₀)
    (hh0w : ((3 / 2 : ℝ) * (2 : ℝ) ^ (predictionP row)) * signH row N ≤ h0w)
    (hsmall : 3 * (2 : ℝ) ^ (predictionP row) * signH row N ≤ 1 / 4)
    (hUge : predictionTheta row N lval ≤ micJVelU k) :
    ∫ u in (0 : ℝ)..signH row N,
        micJVelShellTerm (f := f) flow row N lval s z ζ k u
      ≤ micJVelShellConst row Cv Cw *
          (micJVelC row lval k) ^ (2 * (row.d : ℝ)) *
          (micJVelU k) ^ ((1 - 2 * (row.d : ℝ)) / (2 - (row.d : ℝ))) := by
  classical
  have hα : IsRieszExponent α := ⟨hα1, hα3⟩
  have hd1 : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hd12 : (row.d : ℝ) < 1 / 2 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hlpos : 0 < lval := by
    rcases hlval with h | h <;> rw [h]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh : lval ≤ signH row N := by
    rcases hlval with h | h <;> rw [h]
    · exact signB_le_signH row hrow hN
    · exact signBPrime_le_signH row hrow hN
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hlpos
  have hp0 : 0 < predictionP row := predictionP_pos_s1 hd1
  have hp1 : 1 ≤ predictionP row := by
    unfold predictionP
    rw [le_div_iff₀ (by linarith : 0 < 1 - (row.d : ℝ))]
    linarith
  have h2p_pos : 0 < (2 : ℝ) ^ predictionP row := Real.rpow_pos_of_pos (by norm_num) _
  have h2p_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ predictionP row := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp1
  have hposH : 0 < signH row N := signH_pos' row hN
  have hhle1 : signH row N ≤ 1 := signH_le_one' row hrow hN
  have hθle1 : predictionTheta row N lval ≤ 1 :=
    predictionTheta_le_one_s1 hd1 hN hlpos hlh
  set p : ℝ := predictionP row with hpdef
  set d : ℝ := (row.d : ℝ) with hddef
  set Cr : ℝ := (3 / 2 : ℝ) * (2 : ℝ) ^ p with hCrdef
  have hCrpos : 0 < Cr := by rw [hCrdef]; positivity
  have hCr_ge1 : 1 ≤ Cr := by
    rw [hCrdef]
    nlinarith [h2p_ge2]
  set U : ℝ := micJVelU k with hUdef
  set c : ℝ := micJVelC row lval k with hcdef
  have hU0 : 0 < U := by rw [hUdef]; exact micJVelU_pos k
  have hc0 : 0 < c := by rw [hcdef]; exact micJVelC_pos hlpos k
  have hU_eq : U = (1 / 2 : ℝ) ^ k := by rw [hUdef]; rfl
  have hc_eq : c = lval * U ^ (-p) := by
    rw [hcdef, hUdef, hpdef]; rfl
  have hUge' : predictionTheta row N lval ≤ U := by
    rw [hUdef]; exact hUge
  -- `c ≤ h` from `θ ≤ U`
  have hc_le_h : c ≤ signH row N := by
    have hpowU : U ^ (-p) ≤ predictionTheta row N lval ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hθpos hUge' (by linarith [hp0])
    have hθdec : predictionTheta row N lval ^ (-p) =
        predictionTheta row N lval ^ (-p - 1) * predictionTheta row N lval := by
      have h := Real.rpow_add hθpos (-p - 1) (1 : ℝ)
      have hexp : (-p - 1) + 1 = -p := by ring
      rw [hexp, Real.rpow_one] at h
      exact h
    have hθpow := micJVel_lval_theta_pow hd1 hN hlpos hlh
    calc c = lval * U ^ (-p) := hc_eq
      _ ≤ lval * predictionTheta row N lval ^ (-p) :=
          mul_le_mul_of_nonneg_left hpowU hlpos.le
      _ = lval * (predictionTheta row N lval ^ (-p - 1) *
            predictionTheta row N lval) := by rw [hθdec]
      _ = (lval * predictionTheta row N lval ^ (-p - 1)) *
            predictionTheta row N lval := by ring
      _ = signH row N * predictionTheta row N lval := by
          have hθpow' : lval * predictionTheta row N lval ^ (-p - 1) =
              signH row N := by
            have h := micJVel_lval_theta_pow (row := row) hd1 hN hlpos hlh
            rwa [show predictionP row = p from hpdef.symm] at h
          rw [hθpow']
      _ ≤ signH row N := by nlinarith [hθle1, hposH]
  have hsmall' : 3 * (2 : ℝ) ^ p * signH row N ≤ 1 / 4 := by
    simpa [hpdef] using hsmall
  have hh0w' : Cr * signH row N ≤ h0w := by
    simpa [hCrdef, hpdef] using hh0w

  set coeffBound : ℝ := 2 * U⁻¹ * c ^ (-(2 - d)) with hcoeffBdef
  have hcoeff_nn : 0 ≤ coeffBound := by
    have hpow : 0 < c ^ (-(2 - d)) := Real.rpow_pos_of_pos hc0 _
    rw [hcoeffBdef]; positivity
  have hTint : IntervalIntegrable
      (micJVelShellTerm (f := f) flow row N lval s z ζ k) volume
      (0 : ℝ) (signH row N) :=
    micJVelShellTerm_intervalIntegrable flow hbase hα row hrow hd1 hN hlpos hlh hs z ζ k
  let Tterm : ℝ → ℝ := micJVelShellTerm (f := f) flow row N lval s z ζ k
  set Aforce : ℝ := micJVelAforce row Cv with hAforcedef
  set Bforce : ℝ := micJVelBforce row Cw with hBforcedef
  have hAforce_eq : Aforce = Cv * 8 * (3 * (2 : ℝ) ^ p) ^ (1 + d) := by
    rw [hAforcedef, micJVelAforce, hpdef, hddef]
  have hBforce_eq : Bforce = Cw * Cr ^ 3 := by
    rw [hBforcedef, micJVelBforce, hCrdef, hpdef]
  have hAforce0 : 0 ≤ Aforce := by
    rw [hAforce_eq]
    have h3p : 0 < (3 : ℝ) * (2 : ℝ) ^ p := by positivity
    have := Real.rpow_nonneg h3p.le (1 + d)
    positivity
  have hBforce0 : 0 ≤ Bforce := by
    rw [hBforce_eq]
    exact mul_nonneg hCw0 (pow_nonneg hCrpos.le 3)
  let Qfun : ℝ → ℝ := micJVelQ row Cw lval k
  have hQfun_eq : Qfun = fun u => Bforce * c ^ 3 * (c + u) ^ (-2 + d) := by
    funext u
    simp only [Qfun, micJVelQ, hBforcedef, hcdef, hddef]
  have hh0w'' : ((3 / 2 : ℝ) * (2 : ℝ) ^ (predictionP row)) * signH row N ≤ h0w := by
    simpa [hCrdef, hpdef] using hh0w'
  have hsmall'' : 3 * (2 : ℝ) ^ (predictionP row) * signH row N ≤ 1 / 4 := by
    simpa [hpdef] using hsmall'
  have hforce_weighted : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      ∫ z' : Phase, (micJVelForceSet (f := f) flow row N lval s z k u).indicator
        (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z'
        ∂(vlasovMeasure f s) ≤ Qfun u := by
    intro u hu
    have h := micJVel_force_weighted_le (flow := flow) (hbase := hbase) (hframe := hframe)
      (hα := hα) (hrow := hrow) (hd1 := hd1) (hN := hN) (hlpos := hlpos) (hlh := hlh)
      (hCw0 := hCw0) (hh0wpos := hh0wpos) (hweighted := hweighted) (hs := hs) (z := z)
      (ζ := ζ) (k := k) (hc_le_h := by simpa [hcdef] using hc_le_h) (hh0w := hh0w'') u hu
    simpa [Qfun] using h
  have hcoord_bnd_eq : micJVelForceCoordBnd row Cv lval k = Aforce * U ^ 3 * c ^ (1 + d) := by
    simp only [micJVelForceCoordBnd, hAforcedef, hUdef, hcdef, hddef]
  have hforce_coord : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      1 ≤ k →
      ∫ z' : Phase, (micJVelForceSet (f := f) flow row N lval s z k u).indicator
        (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z'
        ∂(vlasovMeasure f s) ≤ Aforce * U ^ 3 * c ^ (1 + d) := by
    intro u hu hk
    have h := micJVel_force_coord_le (flow := flow) (hbase := hbase) (hframe := hframe)
      (hα := hα) (hrow := hrow) (hd1 := hd1) (hN := hN) (hlpos := hlpos) (hlh := hlh)
      (hCv0 := hCv0) (hu0pos := hu0pos) (hcoord := hcoord) (hs := hs) (z := z)
      (ζ := ζ) (k := k) (hc_le_h := by simpa [hcdef] using hc_le_h)
      (hu0h := hu0h) (hsmall := hsmall'') (hk := hk) u hu
    rw [← hcoord_bnd_eq]
    exact h
  have hT_le_force : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      Tterm u ≤ coeffBound * ∫ z' : Phase,
        (micJVelForceSet (f := f) flow row N lval s z k u).indicator
          (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z'
          ∂(vlasovMeasure f s) := by
    intro u hu
    have h := micJVel_shellTerm_le_force (flow := flow) (hbase := hbase) (hframe := hframe)
      (hα := hα) (hrow := hrow) (hd1 := hd1) (hN := hN) (hlpos := hlpos) (hlh := hlh)
      (hs := hs) (z := z) (ζ := ζ) (k := k) hu
    have hcb_eq : micJVelCoeffBnd row lval k = coeffBound := by
      rw [micJVelCoeffBnd, hcoeffBdef, hUdef, hcdef, hddef]
    rw [hcb_eq] at h
    simpa [Tterm] using h
  -- final assembly over shells
  have hcprod : c ^ (-(2 - d)) * c ^ (2 + d) = c ^ (2 * d) := by
    rw [← Real.rpow_add hc0]
    congr 1
    ring
  have hUprod : U ^ (-1 : ℝ) * U ^ (3 * (1 - d) / (2 - d)) =
      U ^ ((1 - 2 * d) / (2 - d)) := by
    rw [← Real.rpow_add hU0]
    congr 1
    have h2d : (2 : ℝ) - d ≠ 0 := by linarith [hd12]
    field_simp [h2d]
    ring
  have hcoeff_eq : coeffBound = 2 * U ^ (-1 : ℝ) * c ^ (-(2 - d)) := by
    rw [hcoeffBdef, ← Real.rpow_neg_one U]
  have halg : ∀ A : ℝ, coeffBound * ((A + Bforce / (1 - d)) * c ^ (2 + d) *
        U ^ (3 * (1 - d) / (2 - d))) =
      2 * (A + Bforce / (1 - d)) * c ^ (2 * d) * U ^ ((1 - 2 * d) / (2 - d)) := by
    intro A
    rw [hcoeff_eq]
    calc 2 * U ^ (-1 : ℝ) * c ^ (-(2 - d)) *
          ((A + Bforce / (1 - d)) * c ^ (2 + d) * U ^ (3 * (1 - d) / (2 - d)))
        = 2 * (A + Bforce / (1 - d)) *
            (U ^ (-1 : ℝ) * U ^ (3 * (1 - d) / (2 - d))) *
            (c ^ (-(2 - d)) * c ^ (2 + d)) := by ring
      _ = 2 * (A + Bforce / (1 - d)) * U ^ ((1 - 2 * d) / (2 - d)) * c ^ (2 * d) := by
            rw [hUprod, hcprod]
      _ = 2 * (A + Bforce / (1 - d)) * c ^ (2 * d) * U ^ ((1 - 2 * d) / (2 - d)) := by ring
  have hconst_eq : micJVelShellConst row Cv Cw =
      2 * (Aforce + Bforce / (1 - d)) := by
    rw [hAforce_eq, hBforce_eq, hpdef, hddef, hCrdef]
    unfold micJVelShellConst
    dsimp only
  have hQcont : ContinuousOn Qfun (Set.Icc (0 : ℝ) (signH row N)) := by
    rw [hQfun_eq]
    have hpow : ContinuousOn (fun u : ℝ => (c + u) ^ (-2 + d))
        (Set.Icc (0 : ℝ) (signH row N)) := by
      refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
      intro u hu; left; linarith [hu.1, hc0]
    exact continuousOn_const.mul hpow
  have hQint : IntervalIntegrable Qfun volume (0 : ℝ) (signH row N) :=
    hQcont.intervalIntegrable_of_Icc hposH.le
  have hc2d_nn : 0 ≤ c ^ (2 * d) := Real.rpow_nonneg hc0.le _
  have hUe_nn : 0 ≤ U ^ ((1 - 2 * d) / (2 - d)) := Real.rpow_nonneg hU0.le _
  by_cases hk0 : k = 0
  · have hU_one : U = 1 := by rw [hU_eq, hk0]; norm_num
    have hmono : ∫ u in (0 : ℝ)..signH row N, Tterm u ≤
        ∫ u in (0 : ℝ)..signH row N, coeffBound * Qfun u := by
      refine intervalIntegral.integral_mono_on hposH.le hTint (hQint.const_mul coeffBound) ?_
      intro u hu
      have h := hT_le_force u hu
      have hle := hforce_weighted u hu
      exact h.trans (mul_le_mul_of_nonneg_left hle hcoeff_nn)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hshift := micJVel_shift_rpow_int_le (d := d) hd12 hc0 hposH.le
    have hQint_eq : ∫ u in (0 : ℝ)..signH row N, Qfun u =
        Bforce * c ^ 3 * ∫ u in (0 : ℝ)..signH row N, (c + u) ^ (-2 + d) := by
      rw [hQfun_eq, intervalIntegral.integral_const_mul]
    have hBc : 0 ≤ Bforce * c ^ 3 := mul_nonneg hBforce0 (pow_nonneg hc0.le 3)
    have hstep : Bforce * c ^ 3 *
          ∫ u in (0 : ℝ)..signH row N, (c + u) ^ (-2 + d) ≤
        Bforce * c ^ 3 * (c ^ (-1 + d) / (1 - d)) :=
      mul_le_mul_of_nonneg_left hshift hBc
    have hstep2 : Bforce * c ^ 3 * (c ^ (-1 + d) / (1 - d)) =
        (Bforce / (1 - d)) * c ^ (2 + d) := by
      have hden : 1 - d ≠ 0 := by linarith
      have hc3 : c ^ 3 * c ^ (-1 + d) = c ^ (2 + d) := by
        rw [← Real.rpow_natCast c 3, ← Real.rpow_add hc0]
        congr 1
        ring
      calc Bforce * c ^ 3 * (c ^ (-1 + d) / (1 - d))
          = (Bforce / (1 - d)) * (c ^ 3 * c ^ (-1 + d)) := by ring
        _ = (Bforce / (1 - d)) * c ^ (2 + d) := by rw [hc3]
    have hUexp : U ^ (3 * (1 - d) / (2 - d)) = 1 := by rw [hU_one]; simp
    have hbound1 : ∫ u in (0 : ℝ)..signH row N, coeffBound * Qfun u ≤
        coeffBound * ((0 + Bforce / (1 - d)) * c ^ (2 + d) *
          U ^ (3 * (1 - d) / (2 - d))) := by
      rw [intervalIntegral.integral_const_mul, hQint_eq]
      have hstep' := mul_le_mul_of_nonneg_left (hstep.trans (le_of_eq hstep2)) hcoeff_nn
      calc coeffBound * (Bforce * c ^ 3 *
            ∫ u in (0 : ℝ)..signH row N, (c + u) ^ (-2 + d))
          ≤ coeffBound * ((Bforce / (1 - d)) * c ^ (2 + d)) := hstep'
        _ = coeffBound * ((0 + Bforce / (1 - d)) * c ^ (2 + d) *
              U ^ (3 * (1 - d) / (2 - d))) := by rw [hUexp]; ring
    rw [intervalIntegral.integral_const_mul] at hbound1
    calc ∫ u in (0 : ℝ)..signH row N, Tterm u
        ≤ coeffBound * ((0 + Bforce / (1 - d)) * c ^ (2 + d) *
            U ^ (3 * (1 - d) / (2 - d))) := hmono.trans hbound1
      _ = 2 * (0 + Bforce / (1 - d)) * c ^ (2 * d) *
            U ^ ((1 - 2 * d) / (2 - d)) := halg 0
      _ ≤ 2 * (Aforce + Bforce / (1 - d)) * c ^ (2 * d) *
            U ^ ((1 - 2 * d) / (2 - d)) := by
        have hcoefle : 2 * (0 + Bforce / (1 - d)) ≤
            2 * (Aforce + Bforce / (1 - d)) := by
          have : 0 ≤ Aforce := hAforce0
          linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoefle hc2d_nn) hUe_nn
      _ = micJVelShellConst row Cv Cw * c ^ (2 * d) *
            U ^ ((1 - 2 * d) / (2 - d)) := by rw [hconst_eq]
  · have hk1 : 1 ≤ k := by omega
    have hU1 : U ≤ 1 / 2 := by
      rw [hU_eq]
      obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
      rw [hj, pow_succ']
      have hpowj : (1 / 2 : ℝ) ^ j ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [hpowj]
    let Mfun : ℝ → ℝ := fun u =>
      min (Aforce * U ^ 3 * c ^ (1 + d)) (Qfun u)
    have hMcont : ContinuousOn Mfun (Set.Icc (0 : ℝ) (signH row N)) := by
      have hprod : ContinuousOn (fun u : ℝ =>
          (Aforce * U ^ 3 * c ^ (1 + d), Qfun u)) (Set.Icc (0 : ℝ) (signH row N)) :=
        continuousOn_const.prodMk hQcont
      have hmincont := continuous_min.comp_continuousOn hprod
      simpa only [Mfun, Function.comp_def] using hmincont
    have hMint : IntervalIntegrable Mfun volume (0 : ℝ) (signH row N) :=
      hMcont.intervalIntegrable_of_Icc hposH.le
    have hmono : ∫ u in (0 : ℝ)..signH row N, Tterm u ≤
        ∫ u in (0 : ℝ)..signH row N, coeffBound * Mfun u := by
      refine intervalIntegral.integral_mono_on hposH.le hTint (hMint.const_mul coeffBound) ?_
      intro u hu
      have h1 := hT_le_force u hu
      have hw := hforce_weighted u hu
      have hc := hforce_coord u hu hk1
      have hmin : ∫ z' : Phase,
          (micJVelForceSet (f := f) flow row N lval s z k u).indicator
            (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z'
            ∂(vlasovMeasure f s) ≤ Mfun u := le_min hc hw
      exact h1.trans (mul_le_mul_of_nonneg_left hmin hcoeff_nn)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hMfun_eq : Mfun = fun u =>
        min (Aforce * U ^ 3 * c ^ (1 + d)) (Bforce * c ^ 3 * (c + u) ^ (-2 + d)) := by
      funext u
      dsimp only [Mfun]
      rw [hQfun_eq]
    have hminint : ∫ u in (0 : ℝ)..signH row N, Mfun u ≤
        (Aforce + Bforce / (1 - d)) * c ^ (2 + d) * U ^ (3 * (1 - d) / (2 - d)) := by
      rw [hMfun_eq]
      exact micJVel_min_int_bound (d := d) (U := U) (c := c)
        (A := Aforce) (B := Bforce) (h := signH row N)
        hd0 hd12 hU0 hU1 hc0 hposH.le hAforce0 hBforce0
    have hbound := hmono.trans (mul_le_mul_of_nonneg_left hminint hcoeff_nn)
    calc ∫ u in (0 : ℝ)..signH row N, Tterm u
        ≤ coeffBound * ((Aforce + Bforce / (1 - d)) * c ^ (2 + d) *
            U ^ (3 * (1 - d) / (2 - d))) := hbound
      _ = 2 * (Aforce + Bforce / (1 - d)) * c ^ (2 * d) *
            U ^ ((1 - 2 * d) / (2 - d)) := halg Aforce
      _ = micJVelShellConst row Cv Cw * c ^ (2 * d) *
            U ^ ((1 - 2 * d) / (2 - d)) := by rw [hconst_eq]
end RieszChaos
