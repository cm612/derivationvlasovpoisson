module

public import ChaosF.Section3.Proofs.WsDefs
public import RepulsiveChaos.Stress.Rest.Growing.BudgetForm
public import RepulsiveChaos.Stress.Rest.Growing.Transition

/-! # Part F, `sel:signed`: the scalar `K = ψ(w)⟨n, M_l n⟩` of an abstract kernel (prefix `ws_`)

The adaptation of `RepulsiveChaos/Stress/Rest/Growing/RadialAC.lean` and of the pointwise bounds of the derivative. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace ChaosF.Proofs

open ChaosF RepulsiveChaos StressChord StressRest MeasureTheory Set Filter Topology

variable [ProfileFamily] {n : ℕ}

/-- `ψ(w) ⟨z, M_l(t) z⟩` with a frozen vector `z`. -/
noncomputable def ws_frozen (a : StressPaths n) (M : Fin n → ℝ → ws_Op) (i l : Fin n) (z : Pos) (t : ℝ) : ℝ :=
  stressPsi (relV a t i l) * inner ℝ z (M l t z)

/-- `K(t) = ψ(w) ⟨n, M_l n⟩`. -/
noncomputable def ws_K (a : StressPaths n) (M : Fin n → ℝ → ws_Op) (i l : Fin n) (t : ℝ) : ℝ :=
  stressPsi (relV a t i l) * inner ℝ (relN a t i l) (M l t (relN a t i l))

theorem ws_K_eq_frozen (a : StressPaths n) (M : Fin n → ℝ → ws_Op) (i l : Fin n) (t : ℝ) :
    ws_K a M i l t = ws_frozen a M i l (relN a t i l) t := rfl

theorem ws_quad_le (A : ws_Op) {Cs : ℝ} (hA : ‖A‖ ≤ Cs) (x y : Pos) : |inner ℝ x (A y)| ≤ Cs * ‖x‖ * ‖y‖ := by
  calc |inner ℝ x (A y)| ≤ ‖x‖ * ‖A y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (Cs * ‖y‖) := mul_le_mul_of_nonneg_left
        ((A.le_opNorm y).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

variable {p : StressParams} {a : StressPaths n} {Cs : ℝ} {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ}

theorem ws_relN_unit (ha : StressData p a) {i l : Fin n} (hil : i ≠ l) {t : ℝ} (ht : t ∈ Icc 0 p.T) :
    ‖relN a t i l‖ = 1 :=
  norm_relN_eq_one a t i l (ha.distinct t ht i l hil).ne'

theorem ws_frozen_abs_le (hK : ws_Ker p a Cs M M' Q) (i l : Fin n) {z : Pos} (hz : ‖z‖ ≤ 1) {t : ℝ}
    (ht : t ∈ Icc 0 p.T) : |ws_frozen a M i l z t| ≤ Cs := by
  have hψ := stressPsi_facts.2.1 (relV a t i l)
  have h := ws_quad_le (M l t) (hK.bound l t ht) z z
  have h2 : Cs * ‖z‖ * ‖z‖ ≤ Cs := by
    have h3 := mul_le_mul_of_nonneg_left hz hK.nonneg
    have h4 := mul_le_mul_of_nonneg_left hz (mul_nonneg hK.nonneg (norm_nonneg z))
    rw [mul_one] at h3 h4
    exact h4.trans h3
  unfold ws_frozen
  rw [abs_mul, abs_of_nonneg hψ.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hψ.2).trans (h.trans h2)

theorem ws_K_abs_le (hK : ws_Ker p a Cs M M' Q) (i l : Fin n) {t : ℝ} (ht : t ∈ Icc 0 p.T) :
    |ws_K a M i l t| ≤ Cs :=
  ws_frozen_abs_le hK i l (norm_relN_le_one a t i l) ht

theorem ws_direction_le (hK : ws_Ker p a Cs M M' Q) (i l : Fin n) {v w : Pos} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {t : ℝ} (ht : t ∈ Icc 0 p.T) :
    |ws_frozen a M i l v t - ws_frozen a M i l w t| ≤ 4 * Cs * crossNorm v w := by
  have hψ := stressPsi_facts.2.1 (relV a t i l)
  unfold ws_frozen
  rw [← mul_sub, abs_mul, abs_of_nonneg hψ.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hψ.2).trans
    (hess_direction_abs_le _ hK.nonneg (hK.bound l t ht) v w hv hw)

theorem ws_psi_ac (ha : StressData p a) (i l : Fin n) :
    AbsolutelyContinuousOnInterval (fun t => stressPsi (relV a t i l)) 0 p.T := by
  have hT : (0:ℝ) ≤ p.T := ha.valid.2.2.1
  have hp : ContDiff ℝ 1 stressPsi := stressPsi_facts.1.of_le (by simp)
  have hW : AbsolutelyContinuousOnInterval (fun t => relV a t i l) 0 p.T := (path_one a ha i).1.sub (path_one a ha l).1
  exact ac_comp_contDiffOn isOpen_univ hp.contDiffOn hT hW (fun _ _ => mem_univ _)

theorem ws_M_contOn (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) (l : Fin n) : ContinuousOn (M l) (Icc 0 p.T) := by
  have h := (hK.ac l).continuousOn
  rwa [uIcc_of_le ha.valid.2.2.1] at h

theorem ws_frozen_ac (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) (i l : Fin n) (z : Pos) :
    AbsolutelyContinuousOnInterval (ws_frozen a M i l z) 0 p.T := by
  have hT : (0:ℝ) ≤ p.T := ha.valid.2.2.1
  have hF : ContDiff ℝ 1 (fun A : ws_Op => inner ℝ z (A z)) :=
    contDiff_const.inner ℝ (contDiff_id.clm_apply contDiff_const)
  have h : AbsolutelyContinuousOnInterval (fun t => inner ℝ z (M l t z)) 0 p.T :=
    ac_comp_contDiffOn isOpen_univ hF.contDiffOn hT (hK.ac l) (fun _ _ => mem_univ _)
  exact (ws_psi_ac ha i l).mul h

theorem ws_K_ac (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {i l : Fin n} (hil : i ≠ l) :
    AbsolutelyContinuousOnInterval (ws_K a M i l) 0 p.T := by
  have hT : (0:ℝ) ≤ p.T := ha.valid.2.2.1
  have hX : AbsolutelyContinuousOnInterval (fun t => relX a t i l) 0 p.T :=
    (path_one a ha i).2.2.1.sub (path_one a ha l).2.2.1
  set U : Set (ws_Op × Pos) := {q | q.2 ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne_fun continuous_snd continuous_const
  have hF : ContDiffOn ℝ 1 (fun q : ws_Op × Pos => inner ℝ (unitDir q.2) (q.1 (unitDir q.2))) U := by
    intro q hq
    have hn : ContDiffAt ℝ 1 (fun q : ws_Op × Pos => ‖q.2‖) q := (contDiffAt_norm ℝ hq).comp q contDiffAt_snd
    have hu : ContDiffAt ℝ 1 (fun q : ws_Op × Pos => unitDir q.2) q :=
      (hn.inv (norm_ne_zero_iff.2 hq)).smul contDiffAt_snd
    have h1 : ContDiffAt ℝ 1 (fun q : ws_Op × Pos => q.1) q := contDiffAt_fst
    have h2 : ContDiffAt ℝ 1 (fun q : ws_Op × Pos => q.1 (unitDir q.2)) q := ContDiffAt.clm_apply h1 hu
    exact (ContDiffAt.inner ℝ hu h2).contDiffWithinAt
  have h := ac_comp_contDiffOn (f := fun q : ws_Op × Pos => inner ℝ (unitDir q.2) (q.1 (unitDir q.2)))
    (g := fun t => (M l t, relX a t i l)) hUo hF hT (ac_prod hT (hK.ac l) hX)
    (fun t ht => norm_pos_iff.1 (ha.distinct t ht i l hil))
  exact (ws_psi_ac ha i l).mul h

theorem ws_K_contOn (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {i l : Fin n} (hil : i ≠ l) :
    ContinuousOn (ws_K a M i l) (Icc 0 p.T) := by
  have h := (ws_K_ac ha hK hil).continuousOn
  rwa [uIcc_of_le ha.valid.2.2.1] at h

/-- The derivative of `ψ ⟨z, M z⟩` with a frozen unit vector. -/
theorem ws_frozen_deriv (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {Cψ : ℝ}
    (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) (i l : Fin n) :
    ∀ᵐ t, t ∈ Ioo 0 p.T → ∀ z : Pos, ‖z‖ = 1 → DifferentiableAt ℝ (ws_frozen a M i l z) t ∧
      |deriv (ws_frozen a M i l z) t| ≤ (Cψ + 1) * Cs * (‖dimAccel p a t i‖ + ‖dimAccel p a t l‖) + Q l t := by
  have hp : ContDiff ℝ 1 stressPsi := stressPsi_facts.1.of_le (by simp)
  filter_upwards [(path_one a ha i).2.1, (path_one a ha l).2.1, hK.deriv l] with t hi hl hM ht z hz
  have htc := Ioo_subset_Icc_self ht
  have hCs := hK.nonneg
  have hCψ0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
  obtain ⟨hMd, hMb⟩ := hM ht
  have hψ' : HasDerivAt (fun s => stressPsi (relV a s i l))
      (fderiv ℝ stressPsi (relV a t i l) (dimAccel p a t i - dimAccel p a t l)) t :=
    ((hp.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t ((hi ht).sub (hl ht))
  have hq := (hasDerivAt_const t z).inner ℝ (hMd.clm_apply (hasDerivAt_const t z))
  have hd := hψ'.mul hq
  simp only [inner_zero_left, add_zero, map_zero] at hd
  have hd' : HasDerivAt (ws_frozen a M i l z)
      (fderiv ℝ stressPsi (relV a t i l) (dimAccel p a t i - dimAccel p a t l) * inner ℝ z (M l t z) +
        stressPsi (relV a t i l) * inner ℝ z (M' l t z)) t := hd
  refine ⟨hd'.differentiableAt, ?_⟩
  rw [hd'.deriv]
  have hψ := stressPsi_facts.2.1 (relV a t i l)
  have h1 : |fderiv ℝ stressPsi (relV a t i l) (dimAccel p a t i - dimAccel p a t l)| ≤
      Cψ * (‖dimAccel p a t i‖ + ‖dimAccel p a t l‖) := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ stressPsi (relV a t i l)).le_opNorm _).trans
      (mul_le_mul (hCψ _) (norm_sub_le _ _) (norm_nonneg _) hCψ0)
  have h2 : |inner ℝ z (M l t z)| ≤ Cs := by
    have h := ws_quad_le (M l t) (hK.bound l t htc) z z
    rwa [hz, mul_one, mul_one] at h
  have h3 : |inner ℝ z (M' l t z)| ≤ Q l t + Cs * ‖dimAccel p a t l‖ := by
    have h := ws_quad_le (M' l t) le_rfl z z
    rw [hz, mul_one, mul_one] at h
    exact h.trans hMb
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hψ.1]
  have k1 := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hCψ0 (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have k2 := (mul_le_of_le_one_left (abs_nonneg _) hψ.2).trans h3
  have k3 := mul_nonneg hCs (norm_nonneg (dimAccel p a t i))
  linarith

/-- The derivative of `K`, with the free derivative `Q` and the transverse term of the turning of `n`. -/
theorem ws_K_deriv (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {Cψ : ℝ}
    (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) {i l : Fin n} (hil : i ≠ l) :
    ∀ᵐ t, t ∈ Ioo 0 p.T → DifferentiableAt ℝ (ws_K a M i l) t ∧
      |deriv (ws_K a M i l) t| ≤ (Cψ + 1) * Cs * (‖dimAccel p a t i‖ + ‖dimAccel p a t l‖) + Q l t +
        2 * Cs * (stressPsi (relV a t i l) * ((relR a t i l)⁻¹ * ‖perpV a t i l‖)) := by
  have hp : ContDiff ℝ 1 stressPsi := stressPsi_facts.1.of_le (by simp)
  filter_upwards [(path_one a ha i).2.1, (path_one a ha l).2.1, hK.deriv l] with t hi hl hM ht
  have htc := Ioo_subset_Icc_self ht
  have hCs := hK.nonneg
  have hCψ0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
  have hr : 0 < relR a t i l := ha.distinct t htc i l hil
  obtain ⟨hMd, hMb⟩ := hM ht
  have hX : HasDerivAt (fun s => relX a s i l) (relV a t i l) t :=
    ((path_one a ha i).2.2.2 t ht).sub ((path_one a ha l).2.2.2 t ht)
  have hne : relX a t i l ≠ 0 := norm_pos_iff.1 hr
  set N' : Pos := (relR a t i l)⁻¹ • perpV a t i l with hN'
  have hN : HasDerivAt (fun s => relN a s i l) N' t := by
    have h := unitDir_hasDerivAt hX hne
    have e : ‖relX a t i l‖⁻¹ • (relV a t i l - inner ℝ (unitDir (relX a t i l)) (relV a t i l) •
        unitDir (relX a t i l)) = N' := by
      rw [hN']
      unfold perpV
      rw [real_inner_comm]
      rfl
    rw [e] at h
    exact h
  have hψ' : HasDerivAt (fun s => stressPsi (relV a s i l))
      (fderiv ℝ stressPsi (relV a t i l) (dimAccel p a t i - dimAccel p a t l)) t :=
    ((hp.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t ((hi ht).sub (hl ht))
  have hq := hN.inner ℝ (hMd.clm_apply hN)
  have hd : HasDerivAt (ws_K a M i l)
      (fderiv ℝ stressPsi (relV a t i l) (dimAccel p a t i - dimAccel p a t l) *
          inner ℝ (relN a t i l) (M l t (relN a t i l)) +
        stressPsi (relV a t i l) * (inner ℝ (relN a t i l) (M' l t (relN a t i l) + M l t N') +
          inner ℝ N' (M l t (relN a t i l)))) t := hψ'.mul hq
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  have hψ := stressPsi_facts.2.1 (relV a t i l)
  have hu : ‖relN a t i l‖ = 1 := ws_relN_unit ha hil htc
  have hN'n : ‖N'‖ = (relR a t i l)⁻¹ * ‖perpV a t i l‖ := by
    rw [hN', norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hr.le)]
  have h1 : |fderiv ℝ stressPsi (relV a t i l) (dimAccel p a t i - dimAccel p a t l)| ≤
      Cψ * (‖dimAccel p a t i‖ + ‖dimAccel p a t l‖) := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ stressPsi (relV a t i l)).le_opNorm _).trans
      (mul_le_mul (hCψ _) (norm_sub_le _ _) (norm_nonneg _) hCψ0)
  have h2 : |inner ℝ (relN a t i l) (M l t (relN a t i l))| ≤ Cs := by
    have h := ws_quad_le (M l t) (hK.bound l t htc) (relN a t i l) (relN a t i l)
    rwa [hu, mul_one, mul_one] at h
  have h3 : |inner ℝ (relN a t i l) (M' l t (relN a t i l))| ≤ Q l t + Cs * ‖dimAccel p a t l‖ := by
    have h := ws_quad_le (M' l t) le_rfl (relN a t i l) (relN a t i l)
    rw [hu, mul_one, mul_one] at h
    exact h.trans hMb
  have h4 : |inner ℝ (relN a t i l) (M l t N')| ≤ Cs * ‖N'‖ := by
    have h := ws_quad_le (M l t) (hK.bound l t htc) (relN a t i l) N'
    rwa [hu, mul_one] at h
  have h5 : |inner ℝ N' (M l t (relN a t i l))| ≤ Cs * ‖N'‖ := by
    have h := ws_quad_le (M l t) (hK.bound l t htc) N' (relN a t i l)
    rwa [hu, mul_one] at h
  have h6 : |inner ℝ (relN a t i l) (M' l t (relN a t i l) + M l t N') + inner ℝ N' (M l t (relN a t i l))| ≤
      Q l t + Cs * ‖dimAccel p a t l‖ + 2 * Cs * ‖N'‖ := by
    rw [inner_add_right]
    refine (abs_add_three _ _ _).trans ?_
    linarith
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hψ.1]
  have k1 := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hCψ0 (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have k2 := mul_le_mul_of_nonneg_left h6 hψ.1
  have k3 : stressPsi (relV a t i l) * (Q l t + Cs * ‖dimAccel p a t l‖) ≤ Q l t + Cs * ‖dimAccel p a t l‖ :=
    mul_le_of_le_one_left (add_nonneg (hK.Q0 _ _) (mul_nonneg hCs (norm_nonneg _))) hψ.2
  have k4 := mul_nonneg hCs (norm_nonneg (dimAccel p a t i))
  rw [hN'n] at k2
  nlinarith [k1, k2, k3, k4]

end ChaosF.Proofs
