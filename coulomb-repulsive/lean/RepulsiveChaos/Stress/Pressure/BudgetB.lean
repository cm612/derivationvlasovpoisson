module
public import RepulsiveChaos.Stress.Pressure.BudgetBDecompose

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

noncomputable def pressureBExponent (D sigma : ℝ) : ℝ := 4*D/(1-sigma)+D

noncomputable def pressureBConstant (D sigma : ℝ) : ℝ :=
  ProfileFamily.Cg^2*(9+16*pressureForceGeomConstant sigma+
    (8*pressureForceGeomConstant sigma+16)*(3+2*pressureBExponent D sigma))

theorem pressure_BExponent_ge (D sigma : ℝ) (hD : 0 < D) (hσ : sigma < 1) :
    D ≤ pressureBExponent D sigma ∧ 4*D ≤ pressureBExponent D sigma*(1-sigma) := by
  have hh : 0 < 1-sigma := by linarith
  unfold pressureBExponent
  refine ⟨by linarith [div_nonneg (show 0 ≤ 4*D by positivity) hh.le],?_⟩
  rw [add_mul,div_mul_cancel₀ _ hh.ne']
  linarith [mul_nonneg hD.le hh.le]

theorem pressure_BConstant_pos (D sigma : ℝ) (hD : 0 < D) (hσ : sigma < 1) :
    0 < pressureBConstant D sigma := by
  have hG := pressure_forceGeomConstant_pos sigma hσ
  have hE : 0 < pressureBExponent D sigma := hD.trans_le (pressure_BExponent_ge D sigma hD hσ).1
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  unfold pressureBConstant
  positivity

theorem pressure_budgetB_eq {n : ℕ} (p : StressParams) (a : StressPaths n) (s : ℝ) :
    budgetB p a s = pressureRowCross s (pressureMuRow a) (pressureForceRow p a) := by
  unfold budgetB pressureRowCross pressureMuRow pressureForceRow pressureRow pressureClampedForce
  congr 1
  funext t
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [max_eq_right (show 0 ≤ relR a t i j from norm_nonneg _)]

set_option maxHeartbeats 800000 in
theorem pressure_budgetB_of_inputs {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (K : ℝ) (hK : 1 ≤ K)
    (hFast : (∫ t in Icc 0 s, pressurePairSum a pressureFastMu t) ≤ K)
    (hMix : ∀ u > 0, dimForce p u*pressureRowCross s (pressureShellRow a u) (pressureCountRow a u) ≤ K) :
    budgetB p a s ≤ pressureBConstant p.D p.sigma*logScale p.N*K := by
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  have hCg1 : (1:ℝ) ≤ ProfileFamily.Cg := ProfileFamily.one_le
  have hk : 0 < (p.k:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt ha.valid.2.1)
  have hL := ha.valid.2.2.2.2.2.2.2.1
  have hK0 : 0 < K := by linarith
  have hE := pressure_BExponent_ge p.D p.sigma ha.valid.2.2.2.1 ha.valid.2.2.2.2.2.2.1
  let E := pressureBExponent p.D p.sigma
  obtain ⟨m,hm,hm'⟩ := pressure_dyadic_logCap_general p ha.valid E hE.1
  let e := ((2:ℝ)^m)⁻¹
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hN : 1 ≤ (p.N:ℝ) := by exact_mod_cast (Nat.le_trans (by decide : 1≤2) ha.valid.1)
  have hcap : (p.N:ℝ)^p.D ≤ (2:ℝ)^m :=
    (Real.rpow_le_rpow_of_exponent_le hN hE.1).trans (by nlinarith [show 0 ≤ (p.N:ℝ)^E by positivity])
  have htail := pressure_tiny_tail_le_one p ha.valid E m hE.2 (by nlinarith [show 0 ≤ (p.N:ℝ)^E by positivity])
  let G := pressureForceGeomConstant p.sigma
  have hG : 0 < G := pressure_forceGeomConstant_pos _ ha.valid.2.2.2.2.2.2.1
  have hlog := pressure_logScale_one_le p ha.valid
  let A := 4*ProfileFamily.Cg^2*Real.sqrt K*Real.sqrt p.lam*G
  have hA : 0 < A := by unfold A; positivity
  have hFadm := pressure_forceMajorant_admissible p a ha s hs m
  have hUadm := pressure_farMuMajorant_admissible p a ha s hs m
  have hFastadm := pressure_fastMuRow_admissible p a ha s hs
  have hC := pressure_coveredForceRow_admissible p a ha s hs e
  have hM := pressure_farMuRow_admissible p a ha s hs
  have hNadm := pressure_nearMuRow_admissible p a ha s hs
  have hcm (t : ℝ) (ht : t ∈ Icc 0 s) (i : Fin n) :
      pressureCoveredForceRow p a e t i ≤ pressureForceMajorant p a m t i :=
    pressure_coveredForceRow_le_majorant p a ha m hcap t ⟨ht.1,ht.2.trans hs.2⟩ i
  have hfm (t : ℝ) (ht : t ∈ Icc 0 s) (i : Fin n) :
      pressureFarMuRow a t i ≤ pressureFarMuMajorant a m t i :=
    pressure_farMuRow_le_majorant p a ha m hcap t ⟨ht.1,ht.2.trans hs.2⟩ i
  have hFenergy : pressureRowEnergy s (pressureForceMajorant p a m) ≤ A^2 :=
    pressure_forceMajorant_energy p a ha s hs m K hK0 hMix
  have hfastEnergy := pressure_fastMuRow_energy p a ha s hs K hK0.le hFast
  have hfastE : pressureRowEnergy s (pressureFastMuRow a) ≤ (2*Real.sqrt (p.k:ℝ)*Real.sqrt K)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hk.le,Real.sq_sqrt hK0.le]
    nlinarith [mul_nonneg hk.le hK0.le]
  have hfastCross := pressure_row_cross_bound hFastadm hFadm _ A (by positivity) hA hfastE hFenergy
  have hklam := pressure_k_lam_le_one p ha.valid
  have hroot : Real.sqrt (p.k:ℝ)*Real.sqrt p.lam ≤ 1 := by
    rw [← Real.sqrt_mul hk.le]
    simpa using Real.sqrt_le_sqrt hklam
  have hfastB : pressureRowCross s (pressureFastMuRow a) (pressureCoveredForceRow p a e) ≤ 8*ProfileFamily.Cg^2*G*K := by
    refine (pressure_row_cross_mono hFastadm hC hFastadm hFadm (fun _ _ _ => le_rfl) hcm).trans (hfastCross.trans ?_)
    unfold A
    calc
      _ = 8*ProfileFamily.Cg^2*G*(Real.sqrt K)^2*(Real.sqrt (p.k:ℝ)*Real.sqrt p.lam) := by ring
      _ = 8*ProfileFamily.Cg^2*G*K*(Real.sqrt (p.k:ℝ)*Real.sqrt p.lam) := by rw [Real.sq_sqrt hK0.le]
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hroot (show 0 ≤ 8*ProfileFamily.Cg^2*G*K by positivity)
  have hfarEnergy := pressure_farMuMajorant_energy p a ha s hs m K hK0 hMix
  let B := ((m:ℝ)+1)*(2*Real.sqrt K/Real.sqrt p.lam)
  have hB : 0 < B := by unfold B; positivity
  have hfarE : pressureRowEnergy s (pressureFarMuMajorant a m) ≤ B^2 := by
    refine hfarEnergy.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    unfold B
    gcongr
    linarith
  have hfarCross := pressure_row_cross_bound hUadm hFadm B A hB hA hfarE hFenergy
  have hfarB : pressureRowCross s (pressureFarMuRow a) (pressureCoveredForceRow p a e) ≤ 8*ProfileFamily.Cg^2*((m:ℝ)+1)*G*K := by
    refine (pressure_row_cross_mono hM hC hUadm hFadm hfm hcm).trans (hfarCross.trans_eq ?_)
    unfold A B
    have hsqrt : Real.sqrt p.lam ≠ 0 := (Real.sqrt_pos.2 hL).ne'
    field_simp
    nlinarith [Real.sq_sqrt hK0.le]
  have hnearB := pressure_near_cross_bound p a ha s hs m hcap K hK0.le hMix
  let base (t : ℝ) := 8*ProfileFamily.Cg*(p.k:ℝ)*p.lam*pressurePairSum a pressureFastMu t
  let tail := (p.k:ℝ)^3*(ProfileFamily.Cg*(p.lam*e^(1-p.sigma)))
  let f1 (t : ℝ) := ∑ i, pressureFastMuRow a t i*pressureCoveredForceRow p a e t i
  let f2 (t : ℝ) := ∑ i, pressureFarMuRow a t i*pressureCoveredForceRow p a e t i
  let f3 (t : ℝ) := ∑ i, pressureNearMuRow a t i*pressureCoveredForceRow p a e t i
  have hi0 : IntegrableOn base (Icc 0 s) := (pressure_fastMu_integrable p a ha s hs).const_mul _
  have hiT : IntegrableOn (fun _ : ℝ => tail) (Icc 0 s) := integrableOn_const isCompact_Icc.measure_ne_top
  have hi1 : IntegrableOn f1 (Icc 0 s) := pressure_row_cross_integrable hFastadm hC
  have hi2 : IntegrableOn f2 (Icc 0 s) := pressure_row_cross_integrable hM hC
  have hi3 : IntegrableOn f3 (Icc 0 s) := pressure_row_cross_integrable hNadm hC
  have hright := (((hi0.add hiT).add hi1).add hi2).add hi3
  have hnon (t : ℝ) : 0 ≤ ∑ i, pressureMuRow a t i*pressureForceRow p a t i := by
    unfold pressureMuRow pressureForceRow pressureRow
    exact Finset.sum_nonneg fun i _ => mul_nonneg
      (Finset.sum_nonneg fun j _ => (stressMu_pos_le_one _).1.le)
      (Finset.sum_nonneg fun j _ => (pressure_clampedForce_bound p ha.valid _).1)
  have hmono := integral_mono_of_nonneg (μ:=volume.restrict (Icc 0 s))
    (Filter.Eventually.of_forall hnon) hright (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=s))] with t ht
      exact pressure_budgetB_pointwise p a ha e he he' t ⟨ht.1,ht.2.trans hs.2⟩)
  change _ ≤ ∫ t in Icc 0 s, base t + tail + f1 t + f2 t + f3 t at hmono
  have hi01 : IntegrableOn (fun t => base t+tail) (Icc 0 s) := hi0.add hiT
  have hi012 : IntegrableOn (fun t => base t+tail+f1 t) (Icc 0 s) := hi01.add hi1
  have hi0123 : IntegrableOn (fun t => base t+tail+f1 t+f2 t) (Icc 0 s) := hi012.add hi2
  rw [integral_add hi0123 hi3,integral_add hi012 hi2,integral_add hi01 hi1,integral_add hi0 hiT] at hmono
  have hb : (∫ t in Icc 0 s, base t) ≤ 8*ProfileFamily.Cg*K := by
    unfold base
    rw [integral_const_mul]
    calc
      _ ≤ 8*ProfileFamily.Cg*(p.k:ℝ)*p.lam*K := mul_le_mul_of_nonneg_left hFast (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hklam hK0.le, mul_pos hCg hK0]
  have htB : (∫ _t in Icc 0 s, tail) ≤ ProfileFamily.Cg := by
    rw [setIntegral_const,Measure.real_def,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hs.1,smul_eq_mul]
    have ht := mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ tail by unfold tail; positivity)
    refine ht.trans ?_
    unfold tail e
    have hT0 : 0 ≤ p.T := ha.valid.2.2.1
    have hp0 : 0 ≤ (p.k:ℝ)^3 * p.T * (p.lam * ((2:ℝ)^m)⁻¹ ^ (1 - p.sigma)) := by positivity
    nlinarith only [htail, hCg1, hCg, hp0]
  rw [pressure_budgetB_eq]
  have hmain : pressureRowCross s (pressureMuRow a) (pressureForceRow p a) ≤
      ProfileFamily.Cg^2*(9+16*G+(8*G+16)*(m:ℝ))*K := by
    change pressureRowCross s (pressureMuRow a) (pressureForceRow p a) ≤
      (∫ t in Icc 0 s, base t)+(∫ _t in Icc 0 s, tail)+
        pressureRowCross s (pressureFastMuRow a) (pressureCoveredForceRow p a e)+
        pressureRowCross s (pressureFarMuRow a) (pressureCoveredForceRow p a e)+
        pressureRowCross s (pressureNearMuRow a) (pressureCoveredForceRow p a e) at hmono
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have hG0 := hG.le
    have hC2 : ProfileFamily.Cg ≤ ProfileFamily.Cg^2 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right hC2 hK0.le
    have h2 : 0 ≤ ProfileFamily.Cg^2*G*K := by positivity
    have h3 : 0 ≤ ProfileFamily.Cg^2*K*m := by positivity
    have h4 : 0 ≤ ProfileFamily.Cg^2*G*K*m := by positivity
    have h5 : 0 ≤ ProfileFamily.Cg^2*K := by positivity
    exact hmono.trans (by nlinarith only [hb,htB,hfastB,hfarB,hnearB,hK,h1,h2,h3,h4,h5,hCg1,hK0])
  refine hmain.trans ?_
  unfold pressureBConstant
  change ProfileFamily.Cg^2*(9+16*G+(8*G+16)*(m:ℝ))*K ≤ ProfileFamily.Cg^2*(9+16*G+(8*G+16)*(3+2*E))*logScale p.N*K
  have hCg2 : 0 < ProfileFamily.Cg^2 := by positivity
  apply mul_le_mul_of_nonneg_right _ hK0.le
  have key : (9+16*G+(8*G+16)*(m:ℝ)) ≤ (9+16*G+(8*G+16)*(3+2*E))*logScale p.N := by
    nlinarith only [mul_le_mul_of_nonneg_left hm' (show 0 ≤ 8*G+16 by positivity),
    mul_le_mul_of_nonneg_left hlog (show 0 ≤ 9+16*G by positivity)]
  calc ProfileFamily.Cg^2*(9+16*G+(8*G+16)*(m:ℝ)) ≤ ProfileFamily.Cg^2*((9+16*G+(8*G+16)*(3+2*E))*logScale p.N) :=
        mul_le_mul_of_nonneg_left key hCg2.le
    _ = _ := by ring

end RepulsiveChaos
