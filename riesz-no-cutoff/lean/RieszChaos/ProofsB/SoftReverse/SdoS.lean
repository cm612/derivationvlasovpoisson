module

public import RieszChaos.ProofsB.SoftReverse.SdoV
public import RieszChaos.ProofsB.ECM1Pbound

/-! # Sup bounds for `P = kp10P` (prefix `sdo_`, step S5)

`P_sup`: Grönwall (`m4_gronwall_sup_bound`) applied to the clamped kernel with the sup bound
`C'/d²` of `W`, the column bound `C'`, and the symmetrised time bound `C'/d`.
`P_sup'`: from the Volterra identity and `P_sup`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

theorem sdo_P_sup {C' d T : ℝ} {W : ℝ → Phase → Phase → ℝ}
    [MeasureTheory.Measure.IsOpenPosMeasure μ]
    (h : SdoKer C' d T μ W) {Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tt)
    (hM : ∀ r, ‖Tt r‖ ≤ C')
    (hrep : ∀ r, RepresentsIntegralOperator (fun z z' => W (kpProj 0 T r) z z') (Tt r)) :
    ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
      |M6.kp10P h.wk Tt s t z z'| ≤ C' * Real.exp (4 * C' * T) / d := by
  intro s0 hs0 t ht z z'
  have hT0 : 0 ≤ T := h.T_pos.le
  have hC0 : 0 ≤ C' := by linarith [h.C'_one]
  obtain ⟨CP, hCP0, hCP⟩ := kp10_bdd_R (μ := μ) h.wk hTc hM (R := T) hT0
  have hmemT : ∀ r : ℝ, kpProj 0 T r ∈ Icc (-T) T := fun r =>
    ⟨by linarith [(kpProj_mem hT0 r).1], (kpProj_mem hT0 r).2⟩
  have htT : ∀ v ∈ softTimeInterval T, v ∈ Icc (-T) T := fun v hv =>
    ⟨by linarith [hv.1], hv.2⟩
  have hPb : ∀ r z0 z1, |M6.kp10P h.wk Tt (kpProj 0 T r) t z0 z1| ≤ CP := fun r z0 z1 =>
    hCP _ (hmemT r) t (htT t ht) z0 z1
  have hKb : ∀ r z0 z1, |W (kpProj 0 T r) z0 z1| ≤ C' / d ^ 2 := fun r z0 z1 =>
    h.sup _ (kpProj_mem hT0 r) z0 z1
  have hcol : ∀ u ∈ Icc 0 T, ∀ z0 : Phase, ∫ w, |W (kpProj 0 T u) w z0| ∂μ ≤ C' := by
    intro u hu z0
    rw [kpProj_of_mem hu]
    exact h.col u hu z0
  have hcore : ∀ s1 ∈ Icc 0 T, ∀ z0 z1 : Phase,
      M6.kp10P h.wk Tt (kpProj 0 T t) t z0 z1 - M6.kp10P h.wk Tt (kpProj 0 T s1) t z0 z1
        = ∫ u in s1..t, bi_Gk μ (fun r a b => W (kpProj 0 T r) a b)
            (fun r a b => M6.kp10P h.wk Tt (kpProj 0 T r) t a b) u z0 z1 := by
    intro s1 hs1 z0 z1
    exact bi_core (μ := μ) (a := 0) (b := T) (t := t) (Tx := Tt) hTc hM
      (Kc := fun r a b => W (kpProj 0 T r) a b)
      (Pk := fun r a b => M6.kp10P h.wk Tt (kpProj 0 T r) t a b)
      (Pc := fun r => bi_Pg Tt t (kpProj 0 T r))
      h.wk.cont hKb hrep (sdo_P_clamp_cont hT0 h.wk hTc hM t) hPb
      (sdo_bi_Pg_cont hTc hM t |>.comp (kpProj_continuous 0 T))
      (fun r => by
        have h1 := kp10_represents h.wk hTc hM hrep (kpProj 0 T r) t
        have hop : P_R (fun a b => pr_U Tt a b) (kpProj 0 T r) t
            = bi_Pg Tt t (kpProj 0 T r) := by
          simp only [P_R, bi_Pg, ContinuousLinearMap.mul_def]
        rw [← hop]
        exact h1)
      (fun r hr => by
        show bi_Pg Tt t (kpProj 0 T r) = bi_Pg Tt t r
        rw [kpProj_of_mem hr])
      hs1 ⟨ht.1, ht.2⟩ z0 z1
  have hself : ∀ z0 z1 : Phase, M6.kp10P h.wk Tt (kpProj 0 T t) t z0 z1 = 0 := by
    intro z0 z1
    rw [kpProj_of_mem ⟨ht.1, ht.2⟩]
    exact sdo_P_diag h.wk t z0 z1
  have hH1 : ∀ s1 ∈ Icc 0 T, ∀ z0 z1 : Phase,
      |∫ u in s1..t, ((fun r a b => W (kpProj 0 T r) a b) u z0 z1
        + (fun r a b => W (kpProj 0 T r) a b) u z1 z0)| ≤ C' / d := by
    intro s1 hs1 z0 z1
    have e : ∫ u in s1..t, (W (kpProj 0 T u) z0 z1 + W (kpProj 0 T u) z1 z0)
        = ∫ u in s1..t, (W u z0 z1 + W u z1 z0) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hu' : u ∈ softTimeInterval T := uIcc_subset_Icc hs1 ⟨ht.1, ht.2⟩ hu
      simp only [kpProj_of_mem hu']
    show |∫ u in s1..t, (W (kpProj 0 T u) z0 z1 + W (kpProj 0 T u) z1 z0)| ≤ C' / d
    rw [e]
    exact h.time s1 hs1 t ht z0 z1
  have hres := m4_gronwall_sup_bound (μ := μ)
    (Kx := fun r a b => W (kpProj 0 T r) a b)
    (Pk := fun r a b => M6.kp10P h.wk Tt (kpProj 0 T r) t a b)
    (T0 := T) (t := t) (R := d) (BH1 := C') (CR := C') (Csup := C' / d ^ 2) (CP := CP)
    h.d_pos hC0 hC0 (div_nonneg hC0 (sq_nonneg _)) hCP0 ⟨ht.1, ht.2⟩ h.wk.cont
    (sdo_P_clamp_cont hT0 h.wk hTc hM t) hKb hcol hPb hself hcore hH1 s0 hs0 z z'
  have e : M6.kp10P h.wk Tt (kpProj 0 T s0) t z z' = M6.kp10P h.wk Tt s0 t z z' := by
    rw [kpProj_of_mem hs0]
  rw [← e]
  exact hres

/-- Continuity of the slices `w ↦ W u w z` for `u ∈ [0,T]`. -/
theorem sdo_W_slice_cont {C' d T : ℝ} {W : ℝ → Phase → Phase → ℝ} (h : SdoKer C' d T μ W)
    {u : ℝ} (hu : u ∈ softTimeInterval T) (z0 : Phase) :
    Continuous (fun w : Phase => W u w z0) := by
  have hc : Continuous (fun w : Phase => W (kpProj 0 T u) w z0) :=
    h.wk.cont.comp (f := fun w : Phase => (u, (w, z0)))
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  simpa only [kpProj_of_mem hu] using hc

/-- `P_sup'`: the increment bound `|P_{s,t}| ≤ C |t-s| / d²` from the Volterra identity. -/
theorem sdo_P_sup' {C' d T Cs : ℝ} {W : ℝ → Phase → Phase → ℝ}
    [MeasureTheory.Measure.IsOpenPosMeasure μ]
    (h : SdoKer C' d T μ W) {Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tt)
    (hM : ∀ r, ‖Tt r‖ ≤ C')
    (hrep : ∀ r, RepresentsIntegralOperator (fun z z' => W (kpProj 0 T r) z z') (Tt r))
    (hPs : ∀ u ∈ softTimeInterval T, ∀ v ∈ softTimeInterval T, ∀ z z' : Phase,
      |M6.kp10P h.wk Tt u v z z'| ≤ Cs / d) :
    ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
      |M6.kp10P h.wk Tt s t z z'| ≤ (2 * C' + 2 * Cs * C') * |t - s| / d ^ 2 := by
  intro s hs t ht z z'
  have hC0 : 0 ≤ C' := by linarith [h.C'_one]
  have hd0 : 0 < d := h.d_pos
  have hd1 : d ≤ 1 := h.d_le
  have hCs0 : 0 ≤ Cs / d := (abs_nonneg _).trans (hPs s hs s hs z z)
  have hCs : 0 ≤ Cs := by
    have := mul_nonneg hCs0 hd0.le
    rwa [div_mul_cancel₀ _ hd0.ne'] at this
  have hK : ∀ u ∈ uIoc s t, ‖(W u z z' + W u z' z)
      - ∫ w, (W u w z * M6.kp10P h.wk Tt u t w z' + M6.kp10P h.wk Tt u t z w * W u w z') ∂μ‖
      ≤ 2 * C' / d ^ 2 + 2 * (Cs / d) * C' := by
    intro u hu0
    have hu : u ∈ softTimeInterval T := uIcc_subset_Icc hs ht (uIoc_subset_uIcc hu0)
    have h1 : |W u z z' + W u z' z| ≤ 2 * C' / d ^ 2 := by
      have e1 := h.sup u hu z z'
      have e2 := h.sup u hu z' z
      calc |W u z z' + W u z' z| ≤ |W u z z'| + |W u z' z| := abs_add_le _ _
        _ ≤ C' / d ^ 2 + C' / d ^ 2 := add_le_add e1 e2
        _ = 2 * C' / d ^ 2 := by ring
    have hWz : Continuous (fun w : Phase => |W u w z|) := (sdo_W_slice_cont h hu z).abs
    have hWz' : Continuous (fun w : Phase => |W u w z'|) := (sdo_W_slice_cont h hu z').abs
    have hint1 : Integrable (fun w : Phase => |W u w z|) μ :=
      sdo_int_bdd_cont hWz (B := C' / d ^ 2) (fun w => by rw [abs_abs]; exact h.sup u hu w z)
    have hint2 : Integrable (fun w : Phase => |W u w z'|) μ :=
      sdo_int_bdd_cont hWz' (B := C' / d ^ 2) (fun w => by rw [abs_abs]; exact h.sup u hu w z')
    have hpt : ∀ w : Phase, ‖W u w z * M6.kp10P h.wk Tt u t w z'
        + M6.kp10P h.wk Tt u t z w * W u w z'‖
        ≤ (Cs / d) * |W u w z| + (Cs / d) * |W u w z'| := by
      intro w
      rw [Real.norm_eq_abs]
      have a1 : |W u w z * M6.kp10P h.wk Tt u t w z'| ≤ (Cs / d) * |W u w z| := by
        rw [abs_mul]
        calc |W u w z| * |M6.kp10P h.wk Tt u t w z'| ≤ |W u w z| * (Cs / d) :=
              mul_le_mul_of_nonneg_left (hPs u hu t ht w z') (abs_nonneg _)
          _ = (Cs / d) * |W u w z| := mul_comm _ _
      have a2 : |M6.kp10P h.wk Tt u t z w * W u w z'| ≤ (Cs / d) * |W u w z'| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hPs u hu t ht z w) (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add a1 a2)
    have hgint : Integrable (fun w : Phase => (Cs / d) * |W u w z| + (Cs / d) * |W u w z'|) μ :=
      (hint1.const_mul _).add (hint2.const_mul _)
    have hI : ‖∫ w, (W u w z * M6.kp10P h.wk Tt u t w z'
        + M6.kp10P h.wk Tt u t z w * W u w z') ∂μ‖ ≤ 2 * (Cs / d) * C' := by
      refine (norm_integral_le_of_norm_le hgint (ae_of_all _ hpt)).trans ?_
      rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
        integral_const_mul]
      have c1 := h.col u hu z
      have c2 := h.col u hu z'
      have : (Cs / d) * ∫ w, |W u w z| ∂μ + (Cs / d) * ∫ w, |W u w z'| ∂μ
          ≤ (Cs / d) * C' + (Cs / d) * C' :=
        add_le_add (mul_le_mul_of_nonneg_left c1 hCs0) (mul_le_mul_of_nonneg_left c2 hCs0)
      linarith
    rw [Real.norm_eq_abs]
    have hI' : |∫ w, (W u w z * M6.kp10P h.wk Tt u t w z'
        + M6.kp10P h.wk Tt u t z w * W u w z') ∂μ| ≤ 2 * (Cs / d) * C' := by
      rw [← Real.norm_eq_abs]; exact hI
    exact (abs_sub _ _).trans (add_le_add h1 hI')
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hK
  have hK2 : 2 * C' / d ^ 2 + 2 * (Cs / d) * C' ≤ (2 * C' + 2 * Cs * C') / d ^ 2 := by
    have k1 : Cs / d ≤ Cs / d ^ 2 :=
      div_le_div_of_nonneg_left hCs (by positivity) (by nlinarith)
    have k2 : 2 * (Cs / d) * C' ≤ 2 * (Cs / d ^ 2) * C' :=
      mul_le_mul_of_nonneg_right (by linarith) hC0
    have k3 : (2 * C' + 2 * Cs * C') / d ^ 2 = 2 * C' / d ^ 2 + 2 * (Cs / d ^ 2) * C' := by ring
    linarith
  rw [sdo_P_volterra h hTc hM hrep s hs t ht z z']
  rw [Real.norm_eq_abs] at hbound
  refine hbound.trans ?_
  exact (mul_le_mul_of_nonneg_right hK2 (abs_nonneg _)).trans (le_of_eq (by ring))

end RieszChaos.ProofsB
