module
public import RepulsiveChaos.Stress.Rest.Growing.Remainder

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal
open StressChord

/-- The unfactored G8 derivative estimate, used on the shallow shell in G9. -/
theorem scalarKDeriv_plain_le {n : ℕ} {p : StressParams} (a : StressPaths n)
    (ha : StressData p a) {Cs : ℝ} {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) {Cψ : ℝ}
    (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) {t : ℝ} (ht : t ∈ Icc 0 p.T) {i j : Fin n}
    (hij : i ≠ j) :
    ‖scalarKDeriv p g a t i j‖ ≤
      Cψ * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) * Cs +
        stressPsi (relV a t i j) * (Cs / (1 + p.T) + Cs * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) +
          2 * (Cs * ((relR a t i j)⁻¹ * ‖perpV a t i j‖))) := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hr : 0 < relR a t i j := ha.distinct t ht i j hij
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT hg ht 0)
  have hCψ0 : 0 ≤ Cψ := le_trans (norm_nonneg _) (hCψ 0)
  have hT1 : 0 < 1 + p.T := by linarith
  obtain ⟨-, hψ, -⟩ := (StressChord.stressPsi_facts : _ ∧ (∀ w : Pos, 0 ≤ stressPsi w ∧ stressPsi w ≤ 1) ∧ _)
  have hψ0 : 0 ≤ stressPsi (relV a t i j) := (hψ (relV a t i j)).1
  have hψ1 : stressPsi (relV a t i j) ≤ 1 := (hψ (relV a t i j)).2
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
  exact hK

/-- Common nonnegative time majorant for shallow and frozen-direction
excursions. Multiplying its integral by lambda yields the three G9 budgets. -/
noncomputable def growingTransitionDensity {n : ℕ} (p : StressParams) (a : StressPaths n)
    (Cs Cψ : ℝ) (i j : Fin n) (t : ℝ) : ℝ :=
  Cs / (1+p.T) + (Cψ+1)*Cs*
    (stressMu (relR a t i j)*(‖dimAccel p a t i‖+‖dimAccel p a t j‖)) +
    (32*ProfileFamily.Cg*Cs/p.lam)*(dimForce p (relR a t i j)*stressPsi (relV a t i j)*‖perpV a t i j‖)

theorem growingTransitionDensity_nonneg {n : ℕ} {p : StressParams} (a : StressPaths n)
    (hp : p.Valid) {Cs Cψ : ℝ} (hCs : 0 ≤ Cs) (hCψ : 0 ≤ Cψ)
    (i j : Fin n) (t : ℝ) : 0 ≤ growingTransitionDensity p a Cs Cψ i j t := by
  have hT := hp.2.2.1
  have hlam := hp.2.2.2.2.2.2.2.1
  have hμ := (stressMu_pos_le_one (relR a t i j)).1.le
  have hF := dimForce_nonneg hlam.le (norm_nonneg (relX a t i j))
  have hψ := (stressPsi_facts.2.1 (relV a t i j)).1
  have hCg0 : (0:ℝ) ≤ ProfileFamily.Cg := (zero_le_one.trans ProfileFamily.one_le)
  unfold growingTransitionDensity
  exact add_nonneg (add_nonneg (div_nonneg hCs (by linarith : 0 ≤ 1+p.T))
    (mul_nonneg (mul_nonneg (by linarith : 0 ≤ Cψ+1) hCs)
      (mul_nonneg hμ (add_nonneg (norm_nonneg _) (norm_nonneg _)))))
    (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCg0) hCs) hlam.le)
      (mul_nonneg (mul_nonneg hF hψ) (norm_nonneg _)))

theorem growingTransitionDensity_integrable {n : ℕ} {p : StressParams} (a : StressPaths n)
    (ha : StressData p a) (Cs Cψ : ℝ) {i j : Fin n} (hij : i ≠ j) :
    IntegrableOn (growingTransitionDensity p a Cs Cψ i j) (Icc 0 p.T) := by
  have h0 : IntegrableOn (fun _ : ℝ => Cs / (1+p.T)) (Icc 0 p.T) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  unfold growingTransitionDensity
  exact (h0.add ((pair_acc_integrableOn a ha hij).const_mul ((Cψ+1)*Cs))).add
    ((pair_trans_integrableOn a ha hij).const_mul (32*ProfileFamily.Cg*Cs/p.lam))

/-- On the shallow band the singular directional derivative is controlled by
the transverse force budget, since the force is at least lambda/4 there. -/
theorem scalarKDeriv_shallow_le {n : ℕ} {p : StressParams} (a : StressPaths n)
    (ha : StressData p a) {Cs : ℝ} {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g)
    {Cψ : ℝ} (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ)
    {t : ℝ} (ht : t ∈ Icc 0 p.T) {i j : Fin n} (hij : i ≠ j)
    (hr : relR a t i j ∈ Icc (1/4:ℝ) 1) :
    |scalarKDeriv p g a t i j| ≤ growingTransitionDensity p a Cs Cψ i j t := by
  have hT := ha.valid.2.2.1
  have hlam := ha.valid.2.2.2.2.2.2.2.1
  have hσ := ha.valid.2.2.2.2.2.2.1
  have hσ0 := ha.valid.2.2.2.2.2.1
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT hg ht 0)
  have hCψ0 : 0 ≤ Cψ := le_trans (norm_nonneg _) (hCψ 0)
  have hr0 : 0 < relR a t i j := by linarith [hr.1]
  have hCg1 : (1:ℝ) ≤ ProfileFamily.Cg := ProfileFamily.one_le
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le hCg1
  have hF : p.lam/(4*ProfileFamily.Cg) ≤ dimForce p (relR a t i j) := by
    have h1 := env_le_dimForce hσ0 hσ hlam.le hr0
    have hpw : relR a t i j ≤ relR a t i j ^ (1-p.sigma) := by
      conv_lhs => rw [← Real.rpow_one (relR a t i j)]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr.2 (by linarith)
    have hq : (1:ℝ) ≤ relR a t i j ^ (-2:ℝ) := by
      rw [Real.rpow_neg hr0.le]
      exact (one_le_inv₀ (by positivity)).2 (Real.rpow_le_one hr0.le hr.2 (by norm_num))
    have hmin : (1/4:ℝ) ≤ min (relR a t i j ^ (1-p.sigma)) (relR a t i j ^ (-2:ℝ)) :=
      le_min (hr.1.trans hpw) (by linarith)
    refine le_trans ?_ h1
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hmin hlam.le
    have e : ProfileFamily.Cg⁻¹ * (p.lam * min (relR a t i j ^ (1-p.sigma)) (relR a t i j ^ (-2:ℝ))) * (4*ProfileFamily.Cg) = 4 * (p.lam * min (relR a t i j ^ (1-p.sigma)) (relR a t i j ^ (-2:ℝ))) := by
      field_simp
    rw [e]; linarith
  have hψ := stressPsi_facts.2.1 (relV a t i j)
  have hA : 0 ≤ ‖dimAccel p a t i‖ + ‖dimAccel p a t j‖ := by positivity
  have hinv : (relR a t i j)⁻¹ ≤ 4 := by
    rw [inv_eq_one_div,div_le_iff₀ hr0]
    linarith [hr.1]
  have hF' : 8 ≤ 32 * ProfileFamily.Cg * dimForce p (relR a t i j) / p.lam := by
    rw [le_div_iff₀ hlam]
    have := mul_le_mul_of_nonneg_left hF (show 0 ≤ 32*ProfileFamily.Cg by positivity)
    have e : 32*ProfileFamily.Cg*(p.lam/(4*ProfileFamily.Cg)) = 8*p.lam := by field_simp; ring
    linarith
  have hK := scalarKDeriv_plain_le a ha hg hCψ ht hij
  rw [Real.norm_eq_abs] at hK
  refine hK.trans ?_
  unfold growingTransitionDensity
  rw [stressMu_eq_one_of_le hr.2,one_mul]
  have hR : 2*(Cs*((relR a t i j)⁻¹*‖perpV a t i j‖)) ≤
      (32*ProfileFamily.Cg*Cs/p.lam)*(dimForce p (relR a t i j)*‖perpV a t i j‖) := by
    have hh : 2*(relR a t i j)⁻¹ ≤ 32*ProfileFamily.Cg*dimForce p (relR a t i j)/p.lam :=
      (by linarith : 2*(relR a t i j)⁻¹ ≤ 8).trans hF'
    calc
      _ = (2*(relR a t i j)⁻¹)*(Cs*‖perpV a t i j‖) := by ring
      _ ≤ (32*ProfileFamily.Cg*dimForce p (relR a t i j)/p.lam)*(Cs*‖perpV a t i j‖) :=
        mul_le_mul_of_nonneg_right hh (mul_nonneg hCs (norm_nonneg _))
      _ = _ := by ring
  have h1 := mul_le_of_le_one_left (div_nonneg hCs (by linarith : 0 ≤ 1+p.T)) hψ.2
  have h2 := mul_le_of_le_one_left (mul_nonneg hCs hA) hψ.2
  have h3 := mul_le_mul_of_nonneg_left hR hψ.1
  have h3' : stressPsi (relV a t i j) * (2*(Cs*((relR a t i j)⁻¹*‖perpV a t i j‖))) ≤
      (32*ProfileFamily.Cg*Cs/p.lam)*(dimForce p (relR a t i j)*stressPsi (relV a t i j)*‖perpV a t i j‖) := by
    convert h3 using 1 <;> ring
  rw [mul_add,mul_add]
  linarith [h1,h2,h3']

end RepulsiveChaos
