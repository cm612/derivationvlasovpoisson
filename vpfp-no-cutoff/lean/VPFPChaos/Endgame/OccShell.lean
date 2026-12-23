module

public import VPFPChaos.Endgame.OccDual
public import VPFPChaos.Endgame.OccPointwise

/-! # Time spent by a pair at short distances: `occ_shell`

The expected time spent before the stop by a pair at a distance at most `2h`, weighted by the relative speed, is at most `C h³`
(companion note). The proof applies the pair Dynkin inequality of the stop to the occupation test function. -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin VPFPChaos.Stops CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Endgame

variable {I : Interaction}

/-- The expectation of a majorant before the stop. -/
theorem occ_mu_bound {T : ℝ≥0} {c : StopConsts} (hc : c.Ok I T) : ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (ζ : Sp N → ℝ≥0∞), 1 ≤ N → IsGoodStop I T N fIn W c ζ → ∀ ι : Fin 2 → Fin N, Function.Injective ι → ∀ t : ℝ≥0, t ≤ T →
      ∀ (B : ℝ) (H : Phase → ℝ≥0∞), 0 ≤ B → IsMajE I N c.l0 B H →
        ∫⁻ p, (if (t : ℝ≥0∞) < ζ p then perSum I.geom H (relOf fun l => solAt I p.2 p.1.1 t (ι l)) else 0) ∂(PP fIn N W) ≤
          ENNReal.ofReal (Cm * B) := by
  obtain ⟨Cd, hCd, hd⟩ := pair_dual_integralE I c.l0 hc.1
  refine ⟨(ENNReal.ofReal (c.C0 ^ 2) ^ (1 / 256 : ℝ) * Cd ^ (255 / 256 : ℝ)).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro N fIn W ζ hN hζ ι hι t ht B H hB hH
  have hfin : ENNReal.ofReal (c.C0 ^ 2) ^ (1 / 256 : ℝ) * Cd ^ (255 / 256 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCd)
  have h1 := hζ.dual 2 (by norm_num) ι hι t ht (fun w => perSum I.geom H (relOf w))
    ((measurable_perSum I.geom hH.meas).comp (by unfold relOf; fun_prop)) (fun a b w => by simp only [relOf_shift])
  have hl := lam_mem_ok hc ht
  refine h1.trans ?_
  have h2 := (hd N c.A c.κ t hN hl H hH.meas hH.supp).trans (mul_le_mul_right (hH.bound _ hl) _)
  have h3 := ENNReal.rpow_le_rpow h2 (show (0 : ℝ) ≤ 255 / 256 by norm_num)
  refine (mul_le_mul_right h3 _).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 255 / 256), ofReal_rpow_cancel hB, ← mul_assoc,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]

/-- The external flux: `IsGoodStop.flux`, `gradO_pointwise` on `𝒜_2`, `pair_dual_integralE`. -/
theorem occ_flux_bound {T : ℝ≥0} {c : StopConsts} (hc : c.Ok I T) : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (ζ : Sp N → ℝ≥0∞), 3 ≤ N → IsGoodStop I T N fIn W c ζ → ∀ ι : Fin 2 → Fin N, Function.Injective ι → ∀ t : ℝ≥0, t ≤ T →
      ∀ (B : ℝ) (H : Phase → ℝ≥0∞), 0 ≤ B → IsMajE I N c.l0 B H → ∀ (ψ : (Fin 2 → Phase) → ℝ) (K : ℝ), IsC3b ψ K →
        (∀ a b z, ψ (shift a b z) = ψ z) →
        (∀ w ∈ Aset I.ε I.geom N c.A 2, ENNReal.ofReal (gradV ψ w) ≤ perSum I.geom H (relOf w)) →
        ENNReal.ofReal |∫ p, (if (t : ℝ≥0∞) < ζ p then fluxTerm I N ι ψ (solAt I p.2 p.1.1 t) else 0) ∂(PP fIn N W)| ≤ ENNReal.ofReal (Cf * B) := by
  obtain ⟨Cd, hCd, hd⟩ := pair_dual_integralE I c.l0 hc.1
  refine ⟨(ENNReal.ofReal c.CF * Cd ^ (255 / 256 : ℝ)).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro N fIn W ζ hN hζ ι hι t ht B H hB hH ψ K hψ hsh hle
  have hfin : ENNReal.ofReal c.CF * Cd ^ (255 / 256 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCd)
  have hl := lam_mem_ok hc ht
  refine (hζ.flux ι hι t ht ψ K hψ hsh).trans ?_
  have h0 : ∫⁻ z in Aset I.ε I.geom N c.A 2, ENNReal.ofReal (gradV ψ z) ^ (256 / 255 : ℝ) *
      ENNReal.ofReal (wk I N (by norm_num : 0 < 2) c.l0 c.κ t z) ^ (-(1 / 255 : ℝ)) ≤
      ∫⁻ w in Aset I.ε I.geom N c.A 2, perSum I.geom H (relOf w) ^ (256 / 255 : ℝ) *
          ENNReal.ofReal (wk I N (k := 2) (by norm_num) c.l0 c.κ t w) ^ (-(1 / 255 : ℝ)) :=
    setLIntegral_mono' (measurableSet_Aset _ _ _ _ _) fun w hw =>
      mul_le_mul_left (ENNReal.rpow_le_rpow (hle w hw) (by norm_num)) _
  have h2 := h0.trans ((hd N c.A c.κ t (by omega) hl H hH.meas hH.supp).trans (mul_le_mul_right (hH.bound _ hl) _))
  have h3 := ENNReal.rpow_le_rpow h2 (show (0 : ℝ) ≤ 255 / 256 by norm_num)
  refine (mul_le_mul_right h3 _).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 255 / 256), ofReal_rpow_cancel hB, ← mul_assoc,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]

/-! ## E. Before the stop (file `Endgame/OccShell.lean`) -/

/-! ## F. Assembly: proved -/

theorem occ_shell (hocc : OccStar) (T : ℝ≥0) (c : StopConsts) (hc : c.Ok I T) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (ζ : Sp N → ℝ≥0∞), N0 ≤ N → IsGoodStop I T N fIn W c ζ →
      ∀ (i j : Fin N), i ≠ j → ∀ h : ℝ, bR N ≤ h → h ≤ Dd N →
        ∫⁻ p, (∫⁻ u in Icc (0 : ℝ) T, (if (u.toNNReal : ℝ≥0∞) < ζ p then
            ENNReal.ofReal (jb ((solAt I p.2 p.1.1 u.toNNReal i).2 - (solAt I p.2 p.1.1 u.toNNReal j).2)) *
              (if rd I.geom (solAt I p.2 p.1.1 u.toNNReal i).1 (solAt I p.2 p.1.1 u.toNNReal j).1 ≤ 2 * h then 1 else 0)
            else 0)) ∂(PP fIn N W) ≤ ENNReal.ofReal (C * h ^ 3) := by
  obtain ⟨C, N0, hC, hN03, hΨ⟩ := isOcc_exists (I := I) hocc c.l0 hc.1 hc.2.1
  obtain ⟨CK, hCK, hgen⟩ := genO_pointwise I
  obtain ⟨Cχ, hCχ, hgrad⟩ := gradO_pointwise I
  obtain ⟨Cm, hCm, hmu⟩ := occ_mu_bound (I := I) hc
  obtain ⟨Cf, hCf, hfl⟩ := occ_flux_bound (I := I) hc
  set K1 : ℝ := Cm + T * (Cm * (2 * (1 + CK)) + Cf * (2 * (2 + Cχ))) with hK1
  refine ⟨2 * (K1 * C), N0, ?_⟩
  intro N fIn W ζ hN hζ i j hij h hh1 hh2
  have hN3 : 3 ≤ N := hN03.trans hN
  obtain ⟨h8, Ψ, hO⟩ := hΨ N hN h hh1 hh2
  have hh0 : 0 ≤ h := le_trans (by unfold bR; positivity) hh1
  set B : ℝ := C * h ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  set ρ := rStarE N I.ε with hρdef
  have hρ : 0 < ρ := by
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hlog : 0 < Real.log N := Real.log_pos hN1
    rw [hρdef]; unfold rStarE
    split_ifs
    · positivity
    · exact rStar_pos hN3
  set U : ℝ := 2 * c.M * Real.sqrt (Lg N) + 1 with hU
  have hM : 1 ≤ c.M := hc.2.2.2.2.2.1
  have hU1 : 1 ≤ U := by rw [hU]; have : 0 ≤ 2 * c.M * Real.sqrt (Lg N) := by positivity
                         linarith
  obtain ⟨m1, m2, m3⟩ := isMajE_all hρ h8 hO
  have mg := m3.add hB0 (by positivity) (m2.const_mul hCK hB0)
  have mf := (m2.const_mul (show (0 : ℝ) ≤ 2 by norm_num) hB0).add (by positivity) (by positivity) (m1.const_mul hCχ hB0)
  obtain ⟨K, hK⟩ := psiRel_C3b hρ (zero_lt_one.trans_le hU1) hO
  let ι : Fin 2 → Fin N := ![i, j]
  have hι : Function.Injective ι := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [ι]
  have hψsh : ∀ a b w, psiRel I ρ U Ψ (shift a b w) = psiRel I ρ U Ψ w := fun a b w => by unfold psiRel; rw [relOf_shift]
  have hD := hζ.dynkin T le_rfl ι hι (psiRel I ρ U Ψ) K hK (psiRel_nonneg hO) (occObs I.geom h) (occObs_measurable _ _) (occObs_nonneg _ _)
  -- the left side
  have hL : ∀ (p : Sp N) (u : ℝ), (if (u.toNNReal : ℝ≥0∞) < ζ p then
            ENNReal.ofReal (jb ((solAt I p.2 p.1.1 u.toNNReal i).2 - (solAt I p.2 p.1.1 u.toNNReal j).2)) *
              (if rd I.geom (solAt I p.2 p.1.1 u.toNNReal i).1 (solAt I p.2 p.1.1 u.toNNReal j).1 ≤ 2 * h then 1 else 0) else 0) =
        (if (u.toNNReal : ℝ≥0∞) < ζ p then ENNReal.ofReal (occObs I.geom h (fun l => solAt I p.2 p.1.1 u.toNNReal (ι l))) else 0) := by
    have hv : ∀ z : Config N, (fun l => z (ι l)) = ![z i, z j] := fun z => by
      funext l; fin_cases l <;> rfl
    simp only [hv]
    exact fun p u => occObs_if _ _ _ _ _
  rw [lintegral_congr fun p => lintegral_congr fun u => hL p u]
  -- the initial term
  have e1 : ∫⁻ p, (if 0 < ζ p then ENNReal.ofReal (psiRel I ρ U Ψ (fun l => solAt I p.2 p.1.1 0 (ι l))) else 0) ∂(PP fIn N W) ≤
      ENNReal.ofReal (Cm * B) := by
    refine (lintegral_mono fun p => ?_).trans (hmu N fIn W ζ (by omega) hζ ι hι 0 zero_le B _ hB0 m1)
    by_cases hp : 0 < ζ p
    · have hp' : ((0 : ℝ≥0) : ℝ≥0∞) < ζ p := by simpa using hp
      rw [ite_eq_left hp, ite_eq_left hp']
      exact val_pointwise hO _ (good_pair hζ hp' (hι.ne (by decide))).1
    · rw [ite_eq_right hp]; exact zero_le
  -- the time integral
  have e2 : ∀ u ∈ Icc (0 : ℝ) T, (∫⁻ p, (if (u.toNNReal : ℝ≥0∞) < ζ p then
              ENNReal.ofReal (max (genK I.σ (psiRel I ρ U Ψ) (fun l => solAt I p.2 p.1.1 u.toNNReal (ι l))
                (intForce I N (fun l => solAt I p.2 p.1.1 u.toNNReal (ι l))) + occObs I.geom h (fun l => solAt I p.2 p.1.1 u.toNNReal (ι l)) / 2) 0)
              else 0) ∂(PP fIn N W)
            + ENNReal.ofReal |∫ p, (if (u.toNNReal : ℝ≥0∞) < ζ p then fluxTerm I N ι (psiRel I ρ U Ψ) (solAt I p.2 p.1.1 u.toNNReal) else 0) ∂(PP fIn N W)|)
        ≤ ENNReal.ofReal ((Cm * (2 * (1 + CK)) + Cf * (2 * (2 + Cχ))) * B) := by
    intro u hu
    have hu' : u.toNNReal ≤ T := by
      rw [← Real.toNNReal_coe (r := T)]; exact Real.toNNReal_le_toNNReal hu.2
    have g1 := hmu N fIn W ζ (by omega) hζ ι hι u.toNNReal hu' _ _ (by positivity) mg
    have g2 := hfl N fIn W ζ hN3 hζ ι hι u.toNNReal hu' _ _ (by positivity) mf (psiRel I ρ U Ψ) K hK hψsh
      (fun w hw => hgrad hρ hU1 hO w (hw.1 0 1 (by decide)))
    have : (Cm * (2 * (1 + CK)) + Cf * (2 * (2 + Cχ))) * B = Cm * (2 * (B + CK * B)) + Cf * (2 * (2 * B + Cχ * B)) := by ring
    rw [this, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ((lintegral_mono fun p => ?_).trans g1) g2
    by_cases hp : (u.toNNReal : ℝ≥0∞) < ζ p
    · rw [ite_eq_left hp, ite_eq_left hp]
      have hg := good_pair hζ hp (hι.ne (show (0 : Fin 2) ≠ 1 by decide))
      exact hgen (by omega) hρ hU1 h8 hO _ hg.1 hg.2
    · rw [ite_eq_right hp]; exact zero_le
  have e3 := setLIntegral_mono' (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := T)) e2
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)] at e3
  have e4 := hD.trans (add_le_add e1 e3)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at e4
  have e5 := mul_le_mul_right e4 (2 : ℝ≥0∞)
  rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] at e5
  refine e5.trans (le_of_eq ?_)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [hK1, hB]; ring

end VPFPChaos.Endgame
