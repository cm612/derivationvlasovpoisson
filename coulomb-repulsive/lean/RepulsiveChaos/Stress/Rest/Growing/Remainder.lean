module

public import RepulsiveChaos.Stress.Rest.Growing.Bounds
public import RepulsiveChaos.Stress.Correction
public import RepulsiveChaos.Stress.Rest.Budgets
public import RepulsiveChaos.Stress.Chord.Primitive
public import RepulsiveChaos.Stress.Chord.CorrectionPointwise
public import RepulsiveChaos.Stress.Pressure.PhysicalLine

/-! # Growing work: radial remainder budget (blueprint `G8`). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- `r F(r) ≤ Cg λ μ(r)` for `r > 0`. -/
theorem dimStress_le_mu {p : StressParams} (hp : p.Valid) {r : ℝ} (hr : 0 < r) :
    r * dimForce p r ≤ ProfileFamily.Cg * (p.lam * stressMu r) := by
  have hlam : 0 ≤ p.lam := (hp.2.2.2.2.2.2.2.1).le
  have hσ0 : 0 < p.sigma := hp.2.2.2.2.2.1
  have hσ1 : p.sigma < 1 := hp.2.2.2.2.2.2.1
  have hC : 0 ≤ ProfileFamily.Cg := zero_le_one.trans ProfileFamily.one_le
  by_cases h1 : r ≤ 1
  · have hμ : stressMu r = 1 := by
      unfold stressMu
      rw [StressChord.smoothSwitch_zero (by linarith : r - 1 ≤ 0)]
      simp
    rw [hμ, mul_one]
    exact (dimForce_mul_le hp hr.le).trans_eq (by ring)
  · push_neg at h1
    have hss := smoothSwitch_mem_Icc (r - 1)
    have hden : 1 + smoothSwitch (r - 1) * (r - 1) ≤ r := by
      have : smoothSwitch (r - 1) * (r - 1) ≤ r - 1 :=
        mul_le_of_le_one_left (by linarith) hss.2
      linarith
    have hdpos : 0 < 1 + smoothSwitch (r - 1) * (r - 1) := by
      linarith [stressMu_den_ge_one r]
    have key : 1 ≤ stressMu r * r := by
      unfold stressMu
      rw [inv_mul_eq_div, le_div_iff₀ hdpos]
      linarith
    have hF : dimForce p r ≤ ProfileFamily.Cg * (p.lam * r ^ (-2:ℝ)) :=
      dimForce_le_inv_sq hσ0 hσ1 hlam hr
    have h2 : r ^ (-2:ℝ) = (r ^ 2)⁻¹ := by
      rw [Real.rpow_neg hr.le, Real.rpow_two]
    have hinv : r⁻¹ ≤ stressMu r :=
      le_of_mul_le_mul_right (by rw [inv_mul_cancel₀ hr.ne']; exact key) hr
    calc r * dimForce p r ≤ r * (ProfileFamily.Cg * (p.lam * r ^ (-2:ℝ))) := mul_le_mul_of_nonneg_left hF hr.le
      _ = ProfileFamily.Cg * (p.lam * r⁻¹) := by rw [h2]; field_simp
      _ ≤ ProfileFamily.Cg * (p.lam * stressMu r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hlam) hC

/-- `|c(r)| ≤ corrK r F(r)` for the radial correction `c = correctionC p 1`. -/
theorem correction_le_dimStress {p : StressParams} (hp : p.Valid) {r : ℝ} (hr : 0 < r) :
    |correctionC p 1 r| ≤ corrK * (r * dimForce p r) := by
  have h := ((correction_primitive_facts p 1 hp one_pos).2 r hr).1
  calc |correctionC p 1 r| ≤ corrK * (dimStress p r / 1 ^ 2) := h
    _ = corrK * (r * dimForce p r) := by simp [dimStress]

/-- The `StressScore` bounds at a single point of the joint phase. -/
theorem joint_bounds {p : StressParams} (hT : 0 ≤ p.T) {Cs : ℝ} {g : ℝ × Phase → ℝ}
    (hg : StressScore p Cs g) {t : ℝ} (ht : t ∈ Icc 0 p.T) (z : Phase) :
    ‖fderiv ℝ (fun v => velHess g t (z.1, v)) z.2‖ ≤ Cs ∧
    (1 + p.T) * ‖fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t, z) (1, (z.2, 0))‖ ≤ Cs := by
  have h := hg.2.2.2 t ht z
  have h1 := norm_nonneg (velHess g t z)
  have h2 := norm_nonneg (fderiv ℝ (fun v => velHess g t (z.1, v)) z.2)
  have h3 := norm_nonneg (fderiv ℝ (fun x : Pos => velGrad g t (x, z.2)) z.1)
  have h4 := norm_nonneg (fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t, z) (1, (z.2, 0)))
  have hT1 : 0 ≤ 1 + p.T := by linarith
  have hprod := mul_nonneg hT1 (add_nonneg h3 h4)
  constructor
  · nlinarith
  · nlinarith [mul_nonneg hT1 h3]

/-- Splitting the time-velocity direction off the acceleration direction in the joint derivative. -/
theorem fderiv_joint_vel {p : StressParams} {Cs : ℝ} {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g)
    (t : ℝ) (z : Phase) (w : Pos) :
    fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t, z) (0, (0, w)) =
      fderiv ℝ (fun v => velHess g t (z.1, v)) z.2 w := by
  have hH : ContDiff ℝ 1 (fun y : ℝ × Phase => velHess g y.1 y.2) := hg.2.2.1
  have hd : DifferentiableAt ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t, z) :=
    (hH.differentiable (by norm_num)).differentiableAt
  have hL : HasFDerivAt (fun v : Pos => ((t, (z.1, v)) : ℝ × Phase))
      ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) z.2 :=
    (hasFDerivAt_const t z.2).prodMk ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  have hc := hd.hasFDerivAt.comp z.2 hL
  have hfd : fderiv ℝ (fun v => velHess g t (z.1, v)) z.2 =
      (fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t, z)).comp
        ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) :=
    hc.fderiv
  rw [hfd, ContinuousLinearMap.comp_apply]
  congr 1

/-- Pointwise bound for one pair: `|c(r) K'| ≤ 12 (C_ψ+1) C_s λ μ (|a_i|+|a_j|) + 12 C_s λ/(1+T) + 24 C_s F ψ ‖perp‖`. -/
theorem radial_pair_pointwise {n : ℕ} {p : StressParams} (hp : p.Valid) (a : StressPaths n)
    (ha : StressData p a) {Cs : ℝ} {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) {Cψ : ℝ}
    (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) {t : ℝ} (ht : t ∈ Icc 0 p.T) {i j : Fin n}
    (hij : i ≠ j) :
    ‖correctionC p 1 (relR a t i j) * scalarKDeriv p g a t i j‖ ≤
      corrM * (Cψ + 1) * Cs * p.lam * (stressMu (relR a t i j) * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖)) +
        corrM * Cs * p.lam / (1 + p.T) +
        (2 * corrM) * Cs * (dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖) := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hr : 0 < relR a t i j := ha.distinct t ht i j hij
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT hg ht 0)
  have hCψ0 : 0 ≤ Cψ := le_trans (norm_nonneg _) (hCψ 0)
  have hlam : 0 ≤ p.lam := (hp.2.2.2.2.2.2.2.1).le
  have hT1 : 0 < 1 + p.T := by linarith
  obtain ⟨-, hψ, -⟩ := (StressChord.stressPsi_facts : _ ∧ (∀ w : Pos, 0 ≤ stressPsi w ∧ stressPsi w ≤ 1) ∧ _)
  have hψ0 : 0 ≤ stressPsi (relV a t i j) := (hψ (relV a t i j)).1
  have hψ1 : stressPsi (relV a t i j) ≤ 1 := (hψ (relV a t i j)).2
  have hμ := stressMu_pos_le_one (relR a t i j)
  have hvol : volume.real (Icc (0:ℝ) 1) = 1 := by simp
  have hAn : 0 ≤ ‖dimAccel p a t i‖ + ‖dimAccel p a t j‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  -- the acceleration term
  have hI1 : ‖∫ u in Icc (0 : ℝ) 1, hessNN g a t i j u‖ ≤ Cs := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : ℝ) 1) (by simp)
      (f := fun u => hessNN g a t i j u) (fun u _ => by simpa [Real.norm_eq_abs] using hessNN_abs_le hT hg a ht i j u)
    rw [hvol, mul_one] at h
    exact h
  have hX : ‖fderiv ℝ stressPsi (relV a t i j) (dimAccel p a t i - dimAccel p a t j)‖ ≤
      Cψ * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) := by
    calc ‖fderiv ℝ stressPsi (relV a t i j) (dimAccel p a t i - dimAccel p a t j)‖
        ≤ ‖fderiv ℝ stressPsi (relV a t i j)‖ * ‖dimAccel p a t i - dimAccel p a t j‖ :=
          (fderiv ℝ stressPsi (relV a t i j)).le_opNorm _
      _ ≤ Cψ * ‖dimAccel p a t i - dimAccel p a t j‖ :=
          mul_le_mul_of_nonneg_right (hCψ _) (norm_nonneg _)
      _ ≤ Cψ * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) hCψ0
  have hX2 : ‖fderiv ℝ stressPsi (relV a t i j) (dimAccel p a t i - dimAccel p a t j) *
      ∫ u in Icc (0 : ℝ) 1, hessNN g a t i j u‖ ≤
      Cψ * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) * Cs := by
    rw [norm_mul]
    exact mul_le_mul hX hI1 (norm_nonneg _) (mul_nonneg hCψ0 hAn)
  -- the transverse and time-velocity term
  have hB : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖inner ℝ (relN a t i j) (fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t, chordPt a t i j u)
          (1, (chord u (a.v t i) (a.v t j), chord u (dimAccel p a t i) (dimAccel p a t j)))
          (relN a t i j)) +
        2 * inner ℝ (velHess g t (chordPt a t i j u) (relN a t i j)) ((relR a t i j)⁻¹ • perpV a t i j)‖ ≤
      Cs / (1 + p.T) + Cs * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) +
        2 * (Cs * ((relR a t i j)⁻¹ * ‖perpV a t i j‖)) := by
    intro u hu
    have hb1 : ‖fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t, chordPt a t i j u)
        (1, ((chordPt a t i j u).2, 0))‖ ≤ Cs / (1 + p.T) := by
      have h := (joint_bounds hT hg ht (chordPt a t i j u)).2
      rw [le_div_iff₀ hT1]
      linarith
    have hb2 : ‖fderiv ℝ (fun v => velHess g t ((chordPt a t i j u).1, v)) (chordPt a t i j u).2
        (chord u (dimAccel p a t i) (dimAccel p a t j))‖ ≤ Cs * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) := by
      have h1 := (joint_bounds hT hg ht (chordPt a t i j u)).1
      have hWn : ‖chord u (dimAccel p a t i) (dimAccel p a t j)‖ ≤
          ‖dimAccel p a t i‖ + ‖dimAccel p a t j‖ := StressChord.chord_norm_le_sum hu _ _
      calc _ ≤ ‖fderiv ℝ (fun v => velHess g t ((chordPt a t i j u).1, v)) (chordPt a t i j u).2‖ *
            ‖chord u (dimAccel p a t i) (dimAccel p a t j)‖ :=
              (fderiv ℝ (fun v => velHess g t ((chordPt a t i j u).1, v)) (chordPt a t i j u).2).le_opNorm _
        _ ≤ Cs * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) := mul_le_mul h1 hWn (norm_nonneg _) hCs
    have hsplit : fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t, chordPt a t i j u)
          (1, (chord u (a.v t i) (a.v t j), chord u (dimAccel p a t i) (dimAccel p a t j))) =
        fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t, chordPt a t i j u) (1, ((chordPt a t i j u).2, 0)) +
        fderiv ℝ (fun v => velHess g t ((chordPt a t i j u).1, v)) (chordPt a t i j u).2
          (chord u (dimAccel p a t i) (dimAccel p a t j)) := by
      rw [← fderiv_joint_vel hg, ← map_add]
      congr 1
      simp [chordPt]
    have hDu : ‖fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t, chordPt a t i j u)
          (1, (chord u (a.v t i) (a.v t j), chord u (dimAccel p a t i) (dimAccel p a t j)))‖ ≤
        Cs / (1 + p.T) + Cs * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add hb1 hb2)
    have hrel : ‖relN a t i j‖ ≤ 1 := relN_norm_le_one a t i j
    have key : ∀ D : Pos →L[ℝ] Pos, ‖inner ℝ (relN a t i j) (D (relN a t i j))‖ ≤ ‖D‖ := by
      intro D
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      exact le_trans (mul_le_mul_of_nonneg_right hrel (norm_nonneg _))
        (by rw [one_mul]; exact (D.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hrel))
    have hterm1 := key (fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2)
          (t, chordPt a t i j u) (1, (chord u (a.v t i) (a.v t j), chord u (dimAccel p a t i) (dimAccel p a t j))))
    have hv : ‖velHess g t (chordPt a t i j u) (relN a t i j)‖ ≤ Cs := by
      have h3 := (velHess g t (chordPt a t i j u)).le_opNorm (relN a t i j)
      have h4 := velHess_norm_le hT hg ht (chordPt a t i j u)
      exact h3.trans ((mul_le_of_le_one_right (norm_nonneg _) hrel).trans h4)
    have hterm2 : ‖2 * inner ℝ (velHess g t (chordPt a t i j u) (relN a t i j)) ((relR a t i j)⁻¹ • perpV a t i j)‖ ≤
        2 * (Cs * ((relR a t i j)⁻¹ * ‖perpV a t i j‖)) := by
      have hn : ‖(relR a t i j)⁻¹ • perpV a t i j‖ = (relR a t i j)⁻¹ * ‖perpV a t i j‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hr.le)]
      rw [norm_mul, Real.norm_two]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [Real.norm_eq_abs] at *
      rw [hn]
      exact mul_le_mul_of_nonneg_right hv (mul_nonneg (inv_nonneg.2 hr.le) (norm_nonneg _))
    exact (norm_add_le _ _).trans (add_le_add (hterm1.trans hDu) hterm2)
  have hI2 : ‖∫ u in Icc (0 : ℝ) 1, (inner ℝ (relN a t i j) (fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2)
          (t, chordPt a t i j u) (1, (chord u (a.v t i) (a.v t j), chord u (dimAccel p a t i) (dimAccel p a t j)))
          (relN a t i j)) +
        2 * inner ℝ (velHess g t (chordPt a t i j u) (relN a t i j)) ((relR a t i j)⁻¹ • perpV a t i j))‖ ≤
      Cs / (1 + p.T) + Cs * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) +
        2 * (Cs * ((relR a t i j)⁻¹ * ‖perpV a t i j‖)) := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : ℝ) 1) (by simp) hB
    rw [hvol, mul_one] at h
    exact h
  -- the total derivative
  have hK : ‖scalarKDeriv p g a t i j‖ ≤
      Cψ * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) * Cs +
        stressPsi (relV a t i j) * (Cs / (1 + p.T) + Cs * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) +
          2 * (Cs * ((relR a t i j)⁻¹ * ‖perpV a t i j‖))) := by
    unfold scalarKDeriv
    refine (norm_add_le _ _).trans (add_le_add hX2 ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hψ0]
    exact mul_le_mul_of_nonneg_left hI2 hψ0
  -- constants for the correction
  have hc12 : ‖correctionC p 1 (relR a t i j)‖ ≤ corrM * (relR a t i j * dimForce p (relR a t i j)) := by
    rw [Real.norm_eq_abs]
    exact (correction_le_dimStress hp hr).trans
      (mul_le_mul_of_nonneg_right corrK_le_corrM (mul_nonneg hr.le (dimForce_nonneg hlam hr.le)))
  have hcμ : ‖correctionC p 1 (relR a t i j)‖ ≤ corrM * (p.lam * stressMu (relR a t i j)) := by
    rw [Real.norm_eq_abs]
    have h1 := correction_le_dimStress hp hr
    have h2 := mul_le_mul_of_nonneg_left (dimStress_le_mu hp hr) corrK_pos.le
    unfold corrM
    linarith
  have hM0 : 0 ≤ ‖correctionC p 1 (relR a t i j)‖ := norm_nonneg _
  have hμ1 : stressMu (relR a t i j) ≤ 1 := hμ.2
  have hμ0 : 0 ≤ stressMu (relR a t i j) := hμ.1.le
  have hMψ : ‖correctionC p 1 (relR a t i j)‖ * stressPsi (relV a t i j) ≤ corrM * (p.lam * stressMu (relR a t i j)) :=
    (mul_le_of_le_one_right hM0 hψ1).trans hcμ
  have hMψ' : ‖correctionC p 1 (relR a t i j)‖ * stressPsi (relV a t i j) ≤ corrM * p.lam :=
    hMψ.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hlam hμ1) corrM_pos.le)
  have f1 : ‖correctionC p 1 (relR a t i j)‖ * (Cψ * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) * Cs) ≤
      corrM * (p.lam * stressMu (relR a t i j)) * (Cψ * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) * Cs) :=
    mul_le_mul_of_nonneg_right hcμ (by positivity)
  have f2 : ‖correctionC p 1 (relR a t i j)‖ * stressPsi (relV a t i j) * (Cs / (1 + p.T)) ≤
      corrM * p.lam * (Cs / (1 + p.T)) :=
    mul_le_mul_of_nonneg_right hMψ' (div_nonneg hCs hT1.le)
  have f3 : ‖correctionC p 1 (relR a t i j)‖ * stressPsi (relV a t i j) * (Cs * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖)) ≤
      corrM * (p.lam * stressMu (relR a t i j)) * (Cs * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖)) :=
    mul_le_mul_of_nonneg_right hMψ (by positivity)
  have hnn4 : 0 ≤ 2 * (Cs * ((relR a t i j)⁻¹ * ‖perpV a t i j‖)) := by
    have := inv_nonneg.2 hr.le
    positivity
  have f4 : ‖correctionC p 1 (relR a t i j)‖ * stressPsi (relV a t i j) *
      (2 * (Cs * ((relR a t i j)⁻¹ * ‖perpV a t i j‖))) ≤
      (2 * corrM) * Cs * (dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc12 hψ0) hnn4
    have e : corrM * (relR a t i j * dimForce p (relR a t i j)) * stressPsi (relV a t i j) *
        (2 * (Cs * ((relR a t i j)⁻¹ * ‖perpV a t i j‖))) =
        (2 * corrM) * Cs * (dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖) := by
      field_simp
    linarith
  rw [norm_mul]
  have hfin := mul_le_mul_of_nonneg_left hK hM0
  have e1 : corrM * Cs * p.lam / (1 + p.T) = corrM * p.lam * (Cs / (1 + p.T)) := by ring
  linarith [hfin, f1, f2, f3, f4, e1]

/-- Integrability of the norm of the external-plus-force acceleration on `[0,T]`. -/
theorem dimAccel_norm_integrableOn {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    (i : Fin n) : IntegrableOn (fun t => ‖dimAccel p a t i‖) (Icc 0 p.T) := by
  have hF : ContinuousOn (fun t => ∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
      dimForce p (relR a t i j) • relN a t i j) (Icc 0 p.T) := by
    apply continuousOn_finsetSum
    intro j hj
    have hij : i ≠ j := (Finset.mem_filter.1 hj).2
    have hX : ContinuousOn (fun t => relX a t i j) (Icc 0 p.T) :=
      (ha.continuous_x i).sub (ha.continuous_x j)
    have hR : ContinuousOn (fun t => relR a t i j) (Icc 0 p.T) := hX.norm
    have hN : ContinuousOn (fun t => relN a t i j) (Icc 0 p.T) := by
      unfold relN
      exact (hR.inv₀ (fun t ht => (ha.distinct t ht i j hij).ne')).smul hX
    exact (StressRest.budget_pair_cont p a ha i j hij).1.smul hN
  have hI : IntegrableOn (fun t => (∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
      dimForce p (relR a t i j) • relN a t i j) + a.f t i) (Icc 0 p.T) :=
    (hF.integrableOn_compact isCompact_Icc).add (ha.ext_int i)
  exact hI.norm

/-- Integrability of `μ(r_ij) (|a_i|+|a_j|)` on `[0,T]`. -/
theorem pair_acc_integrableOn {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    {i j : Fin n} (hij : i ≠ j) :
    IntegrableOn (fun t => stressMu (relR a t i j) * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖)) (Icc 0 p.T) := by
  have hA : IntegrableOn (fun t => ‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) (Icc 0 p.T) :=
    (dimAccel_norm_integrableOn a ha i).add (dimAccel_norm_integrableOn a ha j)
  have hμ : ContinuousOn (fun t => stressMu (relR a t i j)) (Icc 0 p.T) :=
    (StressRest.budget_pair_cont p a ha i j hij).2.1
  exact (hA.mul_continuousOn hμ isCompact_Icc).congr_fun (fun t _ => mul_comm _ _) measurableSet_Icc

/-- Integrability of the transverse integrand of one pair on `[0,T]`. -/
theorem pair_trans_integrableOn {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    {i j : Fin n} (hij : i ≠ j) :
    IntegrableOn (fun t => dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖) (Icc 0 p.T) := by
  obtain ⟨hF, -, hV, hP⟩ := StressRest.budget_pair_cont p a ha i j hij
  have hψ : ContinuousOn (fun t => stressPsi (relV a t i j)) (Icc 0 p.T) :=
    StressChord.stressPsi_facts.1.continuous.comp_continuousOn hV
  exact ((hF.mul hψ).mul hP.norm).integrableOn_compact isCompact_Icc

/-- Abstract form of `radial_remainder_budget` (the integration part): the pointwise bound `hpt` of the sum of the
pair pieces, for ANY family `F t i j` (it may depend on `t` through the alive bumps), and the acceleration bound `hS1bd`,
give the same conclusion.  Used by `radial_remainder_budget` and by the gated remainder (`gated_remainder`, RS26). -/
theorem radial_remainder_of_pointwise {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {Cψ Cc Cs : ℝ} (hCψ1 : 0 ≤ Cψ + 1) (hCc : 0 ≤ Cc) (hCsn : 0 ≤ Cs)
    (hS1bd : ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i,
      stressMu (relR a t i j) * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) ≤
        Cc * (budgetB p a p.T + p.k * budgetE a p.T))
    (F : ℝ → Fin n → Fin n → ℝ)
    (hpt : ∀ t ∈ Icc 0 p.T, (∑ i, ∑ j ∈ Finset.Ioi i, |F t i j|) ≤
        corrM * (Cψ + 1) * Cs * p.lam * (∑ i, ∑ j ∈ Finset.Ioi i,
            stressMu (relR a t i j) * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖)) +
          (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, corrM * Cs * p.lam / (1 + p.T)) +
        (2 * corrM) * Cs * (∑ i, ∑ j ∈ Finset.Ioi i,
            dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖)) :
    (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, |F t i j|) ≤
      (2 * corrM + corrM * (Cψ + 1) * Cc) * Cs * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
        p.lam * (budgetB p a p.T + p.k * budgetE a p.T)) := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hT1 : 0 < 1 + p.T := by linarith
  have hkn : (0:ℝ) ≤ p.k := Nat.cast_nonneg _
  have hn : (n:ℝ) ≤ p.k := by exact_mod_cast ha.count
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hTmem : p.T ∈ Icc 0 p.T := ⟨hT, le_rfl⟩
  obtain ⟨hWn, hTn, hBn, hEn⟩ := (StressRest.budgets_continuous_nonneg p a ha).2.2.2.1 p.T hTmem
  have hK1 : 0 ≤ corrM * (Cψ + 1) * Cs * p.lam := mul_nonneg (mul_nonneg (mul_nonneg corrM_pos.le hCψ1) hCsn) hlam
  have hK2 : 0 ≤ corrM * Cs * p.lam := mul_nonneg (mul_nonneg corrM_pos.le hCsn) hlam
  have hK3 : 0 ≤ (2 * corrM) * Cs := mul_nonneg (by linarith [corrM_pos]) hCsn
  -- integrability of the three pieces
  have hS1 : IntegrableOn (fun t => ∑ i, ∑ j ∈ Finset.Ioi i,
      stressMu (relR a t i j) * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖)) (Icc 0 p.T) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j hj => pair_acc_integrableOn a ha (Finset.mem_Ioi.1 hj).ne))
  have hS3 : IntegrableOn (fun t => ∑ i, ∑ j ∈ Finset.Ioi i,
      dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖) (Icc 0 p.T) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j hj => pair_trans_integrableOn a ha (Finset.mem_Ioi.1 hj).ne))
  have hc0 : IntegrableOn (fun _ : ℝ => ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, corrM * Cs * p.lam / (1 + p.T))
      (Icc 0 p.T) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hI12 : IntegrableOn (fun t => corrM * (Cψ + 1) * Cs * p.lam * (∑ i, ∑ j ∈ Finset.Ioi i,
      stressMu (relR a t i j) * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖)) +
        (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, corrM * Cs * p.lam / (1 + p.T))) (Icc 0 p.T) :=
    (Integrable.const_mul hS1 (corrM * (Cψ + 1) * Cs * p.lam)).add hc0
  have hRHS : IntegrableOn (fun t => corrM * (Cψ + 1) * Cs * p.lam * (∑ i, ∑ j ∈ Finset.Ioi i,
      stressMu (relR a t i j) * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖)) +
        (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, corrM * Cs * p.lam / (1 + p.T)) +
      (2 * corrM) * Cs * (∑ i, ∑ j ∈ Finset.Ioi i,
        dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖)) (Icc 0 p.T) :=
    hI12.add (Integrable.const_mul hS3 ((2 * corrM) * Cs))
  have hmono : (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i,
        |F t i j|) ≤
      ∫ t in Icc 0 p.T, (corrM * (Cψ + 1) * Cs * p.lam * (∑ i, ∑ j ∈ Finset.Ioi i,
            stressMu (relR a t i j) * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖)) +
          (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, corrM * Cs * p.lam / (1 + p.T)) +
        (2 * corrM) * Cs * (∑ i, ∑ j ∈ Finset.Ioi i,
            dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖)) :=
    integral_mono_of_nonneg
      (ae_of_all _ fun t => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
      hRHS
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hpt t ht)
  rw [integral_add hI12 (Integrable.const_mul hS3 ((2 * corrM) * Cs)),
    integral_add (Integrable.const_mul hS1 _) hc0, integral_const_mul, integral_const_mul,
    setIntegral_const] at hmono
  have hvolT : volume.real (Icc (0:ℝ) p.T) = p.T := by simp [Real.volume_real_Icc_of_le hT]
  rw [smul_eq_mul, hvolT] at hmono
  -- the acceleration term, from `stress_chord_bound` with `H = 1`
  have hS3bd := transverse_budget p a ha
  -- the `1/(1+T)` part
  have hQ : p.T * (corrM * Cs * p.lam / (1 + p.T)) ≤ corrM * Cs * p.lam := by
    rw [← mul_div_assoc, div_le_iff₀ hT1]
    linarith
  have hcard : ∀ i : Fin n, ((Finset.Ioi i).card : ℝ) ≤ n := fun i => by
    have := Finset.card_le_univ (Finset.Ioi i)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hc2 : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, corrM * Cs * p.lam / (1 + p.T)) ≤
      (n:ℝ) * n * (corrM * Cs * p.lam / (1 + p.T)) := by
    calc (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, corrM * Cs * p.lam / (1 + p.T))
        ≤ ∑ i : Fin n, (n:ℝ) * (corrM * Cs * p.lam / (1 + p.T)) :=
          Finset.sum_le_sum fun i _ => by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard i) (div_nonneg hK2 hT1.le)
      _ = (n:ℝ) * n * (corrM * Cs * p.lam / (1 + p.T)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hTc2 : p.T * (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, corrM * Cs * p.lam / (1 + p.T)) ≤
      (p.k:ℝ) ^ 2 * (corrM * Cs * p.lam) := by
    calc p.T * (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, corrM * Cs * p.lam / (1 + p.T))
        ≤ p.T * ((n:ℝ) * n * (corrM * Cs * p.lam / (1 + p.T))) := mul_le_mul_of_nonneg_left hc2 hT
      _ = (n:ℝ) * n * (p.T * (corrM * Cs * p.lam / (1 + p.T))) := by ring
      _ ≤ (n:ℝ) * n * (corrM * Cs * p.lam) := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ ≤ (p.k:ℝ) ^ 2 * (corrM * Cs * p.lam) :=
          mul_le_mul_of_nonneg_right (by nlinarith) hK2
  have h1 := mul_le_mul_of_nonneg_left hS1bd hK1
  have h3 := mul_le_mul_of_nonneg_left hS3bd hK3
  have p1 : 0 ≤ Cs * p.lam * (budgetB p a p.T + p.k * budgetE a p.T) :=
    mul_nonneg (mul_nonneg hCsn hlam) (add_nonneg hBn (mul_nonneg hkn hEn))
  have p2 : 0 ≤ (2 * corrM + corrM * (Cψ + 1) * Cc) * (Cs * p.lam * (p.k:ℝ) ^ 2) :=
    mul_nonneg (by nlinarith [mul_nonneg hCψ1 hCc, corrM_pos, mul_nonneg (mul_nonneg corrM_pos.le hCψ1) hCc]) (mul_nonneg (mul_nonneg hCsn hlam) (sq_nonneg _))
  have p3 : 0 ≤ (corrM * (Cψ + 1) * Cc) * (Cs * (budgetT p a p.T + budgetW p a p.T)) :=
    mul_nonneg (mul_nonneg (mul_nonneg corrM_pos.le hCψ1) hCc) (mul_nonneg hCsn (add_nonneg hTn hWn))
  have p4 : 0 ≤ corrM * (Cs * p.lam * (p.k:ℝ) ^ 2) :=
    mul_nonneg corrM_pos.le (mul_nonneg (mul_nonneg hCsn hlam) (sq_nonneg _))
  have p5 : 0 ≤ (corrM * (Cψ + 1) * Cc) * (Cs * p.lam * (p.k:ℝ) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg corrM_pos.le hCψ1) hCc) (mul_nonneg (mul_nonneg hCsn hlam) (sq_nonneg _))
  have p6 : 0 ≤ (corrM * (Cψ + 1) * Cc) * (Cs * p.lam * (budgetB p a p.T + p.k * budgetE a p.T)) := by
    have := mul_nonneg (mul_nonneg (mul_nonneg corrM_pos.le hCψ1) hCc) p1
    linarith
  have p7 : 0 ≤ corrM * (Cs * p.lam * (budgetB p a p.T + p.k * budgetE a p.T)) :=
    mul_nonneg corrM_pos.le p1
  nlinarith [hmono, h1, h3, hTc2, p1, p2, p3, p4, p5, p6, p7]


/-- (G8) Radial remainder budget: the sum over pairs of `|c(r) K'|` is bounded by the
acceleration budget (`stress_chord_bound`, `H = 1`), the transverse budget (`transverse_budget`)
and the `1/(1+T)` part, which contributes at most `λ k²`. -/
theorem radial_remainder_budget (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → ∀ {Cs : ℝ} (g : ℝ × Phase → ℝ), StressScore p Cs g →
      (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i,
        |correctionC p 1 (relR a t i j) * scalarKDeriv p g a t i j|) ≤
      C * Cs * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
        p.lam * (budgetB p a p.T + p.k * budgetE a p.T)) := by
  obtain ⟨-, -, -, -, -, Cψ, hCψ0, hCψ⟩ := StressChord.stressPsi_facts
  obtain ⟨Cc, hCc, hchord⟩ := stress_chord_bound
  have hCψ1 : 0 ≤ Cψ + 1 := by linarith
  refine ⟨2 * corrM + corrM * (Cψ + 1) * Cc, ?_, ?_⟩
  · have := mul_nonneg (mul_nonneg corrM_pos.le hCψ1) hCc.le
    linarith [corrM_pos]
  intro n p a _hσ _hB' ha Cs g hg
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hCsn : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT hg ⟨le_rfl, hT⟩ 0)
  have hTmem : p.T ∈ Icc 0 p.T := ⟨hT, le_rfl⟩
  have hS1bd : ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i,
      stressMu (relR a t i j) * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) ≤
        Cc * (budgetB p a p.T + p.k * budgetE a p.T) := by
    have hcv : FrameTests.Valid (⟨∅, fun _ _ => (0:ℝ)⟩ : FrameTests 0) := fun b hb => by simp at hb
    have h := (hchord (d := 0) p a ha ⟨fun x => x.elim0, by intro x; exact x.elim0⟩ 1 p.T
      (pressure_speed_one p ha.valid) hTmem _ hcv).1
    simp only [one_mul, div_one, scaledR, scaledAccel, one_pow, inv_one, one_smul] at h
    exact h
  refine radial_remainder_of_pointwise p a ha hCψ1 hCc.le hCsn hS1bd (fun t i j => correctionC p 1 (relR a t i j) * scalarKDeriv p g a t i j) ?_
  intro t ht
  calc (∑ i, ∑ j ∈ Finset.Ioi i, |correctionC p 1 (relR a t i j) * scalarKDeriv p g a t i j|)
      ≤ ∑ i, ∑ j ∈ Finset.Ioi i, (corrM * (Cψ + 1) * Cs * p.lam * (stressMu (relR a t i j) *
            (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖)) + corrM * Cs * p.lam / (1 + p.T) +
            (2 * corrM) * Cs * (dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => by
          rw [← Real.norm_eq_abs]
          exact radial_pair_pointwise ha.valid a ha hg hCψ ht (Finset.mem_Ioi.1 hj).ne
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

end RepulsiveChaos
