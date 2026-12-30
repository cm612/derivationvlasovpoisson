module

public import RieszChaos.ProofsB.SoftReverse.SdoMain
public import RieszChaos.ProofsB.SoftReverse.SdoS
public import RieszChaos.ProofsB.SoftReverse.SdoP
public import RieszChaos.ProofsB.SoftReverse.SdoT
public import RieszChaos.ProofsB.SoftReverse.Sdu1
public import RieszChaos.ProofsB.SoftReverse.SdxC
public import RieszChaos.ProofsB.SoftReverse.SdxP
public import RieszChaos.ProofsB.SoftReverse.SdxRow
public import RieszChaos.ProofsB.SoftReverse.SdxCol
public import RieszChaos.ProofsB.ECM1WeakChainTime
public import RieszChaos.ProofsB.ECM1WeakChainAdjoint

/-! # Identification of the operator record with the kernel-built operators (prefix `sdu_`, item (E))

For any `O : SdyOps C'' d T μ W` built on a kernel `W` satisfying `SdoKer C' d T μ W`, and the clamped generator
`Tx` of `sdo_Tt_exists`: the generator, the propagator, the two-point kernel and the kernel `kpC` all agree with the
kernel-built objects on `[0,T]`, and the derived bounds hold with constants depending only on `C'`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

namespace RieszChaos.ProofsB

/-- `sdu_T`: the generator of any operator record is the clamped generator. -/
theorem sdu_T {C' C'' d T : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} (hker : SdoKer C' d T μ W)
    {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hR : ∀ r, RepresentsIntegralOperator (fun z z' => W (kpProj 0 T r) z z') (Tx r))
    (O : SdyOps C'' d T μ W) :
    ∀ s ∈ softTimeInterval T, O.Tt s = Tx s := by
  intro s hs
  have h1 : RepresentsIntegralOperator (W s) (O.Tt s) := O.T_rep s hs
  have h2 := hR s
  simp only [kpProj_of_mem hs] at h2
  exact M6.m4_represents_unique h1 h2


/-- `sdu_U`: the propagator of any operator record is the propagator of the clamped generator. -/
theorem sdu_U {C' C'' d T : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} (hker : SdoKer C' d T μ W)
    {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tx)
    (hR : ∀ r, RepresentsIntegralOperator (fun z z' => W (kpProj 0 T r) z z') (Tx r))
    (hfix : ∀ r, Tx (kpProj 0 T r) = Tx r) (O : SdyOps C'' d T μ W) :
    ∀ t ∈ softTimeInterval T, ∀ s ∈ softTimeInterval T, O.U t s = pr_U Tx t s := by
  have hT0 : 0 ≤ T := hker.T_pos.le
  have hTd := sdu_T hker hR O
  have hV := kp_isProp (a := 0) (b := T) (K := W) (T := O.Tt)
    (fun r hr => O.T_rep r hr) O.T_cont hT0
  have hid := IsLinearisedPropagator.unique O.prop hV O.T_cont
  have hkp : kpExt O.Tt 0 T = Tx := funext fun r => by
    simp only [kpExt]
    rw [hTd _ (kpProj_mem hT0 r), hfix r]
  intro t ht s hs
  have h := hid s hs t ht
  simp only [hkp] at h
  exact h

/-- `sdu_P`: the two-point kernel of any operator record is `kp10P` of the clamped generator. -/
theorem sdu_P {C' C'' d T : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {W : ℝ → Phase → Phase → ℝ} (hker : SdoKer C' d T μ W)
    {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ C')
    (hR : ∀ r, RepresentsIntegralOperator (fun z z' => W (kpProj 0 T r) z z') (Tx r))
    (hfix : ∀ r, Tx (kpProj 0 T r) = Tx r) (O : SdyOps C'' d T μ W) :
    ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
      O.P s t z z' = M6.kp10P hker.wk Tx s t z z' := by
  intro s hs t ht
  have hU := sdu_U hker hTc hR hfix O
  have hPR : P_R O.U s t = P_R (pr_U Tx) s t := by
    simp only [P_R]
    rw [hU t ht s hs]
  have h1 : RepresentsIntegralOperator (O.P s t) (P_R (pr_U Tx) s t) := by
    rw [← hPR]
    exact O.P_rep s hs t ht
  have h2 : RepresentsIntegralOperator (M6.kp10P hker.wk Tx s t) (P_R (pr_U Tx) s t) :=
    sdo_P_rep hker.wk hTc hM hR s t
  have hX0 : 0 ≤ C' * Real.exp (4 * C' * T) / d :=
    div_nonneg (mul_nonneg (by linarith [hker.C'_one]) (Real.exp_pos _).le) hker.d_pos.le
  have hC0 : 0 ≤ C'' / d := (abs_nonneg _).trans (O.P_sup s hs t ht 0 0)
  have hc1 : Continuous fun p : Phase × Phase => O.P s t p.1 p.2 := (O.P_C1 s hs t ht).continuous
  have hc2 : Continuous fun p : Phase × Phase => M6.kp10P hker.wk Tx s t p.1 p.2 :=
    (sdx_kp10P_contDiff hker.wk hTc hM s t).continuous
  have hb1 : ∀ z z' : Phase, |O.P s t z z'| ≤ C'' / d + C' * Real.exp (4 * C' * T) / d :=
    fun z z' => (O.P_sup s hs t ht z z').trans (by linarith)
  have hb2 : ∀ z z' : Phase, |M6.kp10P hker.wk Tx s t z z'| ≤
      C'' / d + C' * Real.exp (4 * C' * T) / d :=
    fun z z' => (sdo_P_sup hker hTc hM hR s hs t ht z z').trans (by linarith)
  have key := sdu_kernel_eq (μ := μ) (K1 := fun z z' => O.P s t z z')
    (K2 := fun z z' => M6.kp10P hker.wk Tx s t z z') hc1 hc2 hb1 hb2 h1 h2
  intro z z'
  exact congrFun (congrFun key z) z'

/-- `sdu_P_dbd`: a uniform bound on the phase derivative of the two-point kernel of any operator record. -/
theorem sdu_P_dbd {C' C'' d T : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {W : ℝ → Phase → Phase → ℝ} (hker : SdoKer C' d T μ W)
    {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ C')
    (hR : ∀ r, RepresentsIntegralOperator (fun z z' => W (kpProj 0 T r) z z') (Tx r))
    (hfix : ∀ r, Tx (kpProj 0 T r) = Tx r) (O : SdyOps C'' d T μ W) :
    ∃ L : ℝ, ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
      ‖fderiv ℝ (fun p : Phase × Phase => O.P s t p.1 p.2) (z, z')‖ ≤ L := by
  obtain ⟨B, _, hB⟩ := sdx_kp10P_fderiv_bound hker.wk hTc hM (R := T) hker.T_pos.le
  refine ⟨B, fun s hs t ht z z' => ?_⟩
  have hfun : (fun p : Phase × Phase => O.P s t p.1 p.2) =
      (fun p : Phase × Phase => M6.kp10P hker.wk Tx s t p.1 p.2) :=
    funext fun p => sdu_P hker hTc hM hR hfix O s hs t ht p.1 p.2
  rw [hfun]
  exact hB s ⟨by linarith [hs.1, hker.T_pos], hs.2⟩ t ⟨by linarith [ht.1, hker.T_pos], ht.2⟩ (z, z')

/-- `sdu_P_joint`: joint continuity of the two-point kernel (part of the record). -/
theorem sdu_P_joint {C'' d T : ℝ} {μ : Measure Phase} {C' : ℝ} {W : ℝ → Phase → Phase → ℝ}
    (O : SdyOps C'' d T μ W) :
    ContinuousOn (fun q : (ℝ × ℝ) × (Phase × Phase) => O.P q.1.1 q.1.2 q.2.1 q.2.2)
      ((softTimeInterval T ×ˢ softTimeInterval T) ×ˢ (Set.univ : Set (Phase × Phase))) :=
  O.P_cont

/-- `sdu_X`: `kpC` represents `U_{t,s} - 1`, with `C¹` and bounded kernel, and row and column bounds
`∫ |X| ≤ C' e^{2C'} |t-s|`, where the constant depends only on `C'`. -/
theorem sdu_X {C' C'' d T : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {W : ℝ → Phase → Phase → ℝ} (hker : SdoKer C' d T μ W)
    {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ C')
    (hR : ∀ r, RepresentsIntegralOperator (fun z z' => W (kpProj 0 T r) z z') (Tx r))
    (hfix : ∀ r, Tx (kpProj 0 T r) = Tx r) (O : SdyOps C'' d T μ W) :
    ∀ t ∈ softTimeInterval T, ∀ s ∈ softTimeInterval T,
      ∃ X : Phase → Phase → ℝ, X = kpC hker.wk Tx t s ∧ RepresentsIntegralOperator X (O.U t s - 1) ∧
        ContDiff ℝ 1 (fun p : Phase × Phase => X p.1 p.2) ∧
        (∃ B : ℝ, ∀ x : Phase × Phase, ‖fderiv ℝ (fun p : Phase × Phase => X p.1 p.2) x‖ ≤ B) ∧
        (∃ B : ℝ, ∀ z z' : Phase, |X z z'| ≤ B) ∧
        (∀ z : Phase, ∫ z', |X z z'| ∂μ ≤ C' * Real.exp (2 * C') * |t - s|) ∧
        (∀ z' : Phase, ∫ z, |X z z'| ∂μ ≤ C' * Real.exp (2 * C') * |t - s|) := by
  intro t ht s hs
  have hC0 : 0 ≤ C' := by linarith [hker.C'_one]
  have hT0 : 0 ≤ T := hker.T_pos.le
  have hT1 : T ≤ 1 := hker.T_le
  have hU := sdu_U hker hTc hR hfix O t ht s hs
  have hrepC := kpC_represents hker.wk hTc hM hR t s
  have hrepX : RepresentsIntegralOperator (kpC hker.wk Tx t s) (O.U t s - 1) := by
    rw [hU]
    exact hrepC
  have ht' : t ∈ Icc (-T) T := ⟨by linarith [ht.1], ht.2⟩
  have hs' : s ∈ Icc (-T) T := ⟨by linarith [hs.1], hs.2⟩
  have hts : |t - s| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [ht.1, ht.2, hs.1, hs.2],
    by linarith [ht.1, ht.2, hs.1, hs.2]⟩
  have hrow : ∀ r z, ∫ w, |(fun r z z' => W (kpProj 0 T r) z z') r z w| ∂μ ≤ C' :=
    fun r z => hker.row (kpProj 0 T r) (kpProj_mem hT0 r) z
  have hcol : ∀ r w, ∫ z, |(fun r z z' => W (kpProj 0 T r) z z') r z w| ∂μ ≤ C' :=
    fun r w => hker.col (kpProj 0 T r) (kpProj_mem hT0 r) w
  refine ⟨kpC hker.wk Tx t s, rfl, hrepX, sdx_kpC_contDiff hker.wk hTc hM t s, ?_, ?_, ?_, ?_⟩
  · obtain ⟨B, _, hB⟩ := sdx_kpC_fderiv_bound hker.wk hTc hM (R := T) hT0
    exact ⟨B, fun x => hB t ht' s hs' x⟩
  · obtain ⟨B, _, hB⟩ := kp10_kpC_bdd_R hker.wk hTc hM (R := T) hT0
    exact ⟨B, fun z z' => hB t ht' s hs' z z'⟩
  · exact fun z => sdx_row_bound hker.wk hTc hM hR hC0 hrow hT0 ht' hs' hts z
  · exact fun z' => sdx_col_bound hker.wk hTc hM hR hC0 hcol hT0 ht' hs' hts z'

end RieszChaos.ProofsB
