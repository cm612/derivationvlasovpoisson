module
public import RepulsiveChaos.Restart.Shell.Interface

@[expose] public section
namespace RepulsiveChaos
open Set Filter Topology MeasureTheory

/-- The residual cutoff `χ(|x|/ε) · χ(|x|/R)` of the innermost piece `nearPiece 0`. -/
noncomputable abbrev residualCut (χ : ℝ → ℝ) (ε R : ℝ) (x : Pos) : ℝ :=
  χ (‖x‖/ε) * χ (‖x‖/R)

/-- The core force is continuous at every point `x ≠ 0`. -/
theorem iface_coreForce_contAt_ne {c σ : ℝ} (hc : 0 < c) {x : Pos} (hx0 : x ≠ 0) :
    ContinuousAt (coreForce c σ) x := by
  rcases lt_trichotomy ‖x‖ c with h | h | h
  · have hI : ContinuousAt (fun y : Pos => c^(σ-3:ℝ) • unitInnerForce σ y) x :=
      (((unitInner_contDiffOn σ).contDiffAt (isOpen_ne.mem_nhds hx0)).continuousAt).const_smul
        (c^(σ-3:ℝ))
    have hev : coreForce c σ =ᶠ[nhds x] (fun y : Pos => c^(σ-3:ℝ) • unitInnerForce σ y) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
      exact coreForce_inner_eq hc y hy
    exact hI.congr hev.symm
  · exact iface_coreForce_contAt hc h
  · have hO : ContinuousAt unitOuterForce x :=
      (unitOuter_contDiffOn.contDiffAt (isOpen_ne.mem_nhds hx0)).continuousAt
    have hev : coreForce c σ =ᶠ[nhds x] unitOuterForce := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
      exact coreForce_outer_eq y (le_of_lt (show c < ‖y‖ from hy))
    exact hO.congr hev.symm

/-- The core force is continuous at the origin (it vanishes there, with `|F(y)| ≲ |y|^{1-σ}`). -/
theorem iface_coreForce_contAt_zero {c σ CF : ℝ} (hc : 0 < c) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hbF : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, x ≠ 0 →
      ‖iteratedFDeriv ℝ k (unitInnerForce σ) x‖ ≤ CF * ‖x‖^((1-σ) - (k:ℝ))) :
    ContinuousAt (coreForce c σ) 0 := by
  have hz : coreForce c σ 0 = 0 := by simp [coreForce]
  have hle : ∀ y : Pos, ‖y‖ < c → ‖coreForce c σ y‖ ≤ (c^(σ-3:ℝ) * CF) * ‖y‖^(1-σ) := by
    intro y hy
    rw [coreForce_inner_eq hc y hy, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]
    by_cases hy0 : y = 0
    · subst hy0
      simp [unitInnerForce, Real.zero_rpow (by linarith : (1:ℝ)-σ ≠ 0)]
    · have h0 := hbF 0 (by norm_num) y hy0
      simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at h0
      calc c^(σ-3:ℝ) * ‖unitInnerForce σ y‖ ≤ c^(σ-3:ℝ) * (CF * ‖y‖^(1-σ)) :=
            mul_le_mul_of_nonneg_left h0 (Real.rpow_nonneg hc.le _)
        _ = (c^(σ-3:ℝ) * CF) * ‖y‖^(1-σ) := by ring
  unfold ContinuousAt
  rw [hz]
  refine squeeze_zero_norm' (a := fun y : Pos => (c^(σ-3:ℝ) * CF) * ‖y‖^(1-σ)) ?_ ?_
  · filter_upwards [Metric.ball_mem_nhds (0:Pos) hc] with y hy
    have hy' : ‖y‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hy
    exact hle y hy'
  · have ht : Tendsto (fun y : Pos => (c^(σ-3:ℝ) * CF) * ‖y‖^(1-σ)) (nhds 0)
        (nhds ((c^(σ-3:ℝ) * CF) * ‖(0:Pos)‖^(1-σ))) :=
      (((continuous_norm (E := Pos)).rpow_const (fun _ => Or.inr (by linarith))).const_mul _).tendsto 0
    simpa [Real.zero_rpow (by linarith : (1:ℝ)-σ ≠ 0)] using ht

/-- (RD10) The residual piece `nearPiece 0 = χ(|x|/ε) χ(|x|/R) coreForce` is continuous, odd,
supported in `|x| ≤ 2ε < 4 N^{-5}` and bounded by `C core^{-2}`. -/
theorem residual_piece_props {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (δ σ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (M m : ℕ) (ε : ℝ), DyadicData δ N M m ε →
      Continuous (nearPiece χ δ σ N ε 0) ∧ (∀ x, nearPiece χ δ σ N ε 0 (-x) = -nearPiece χ δ σ N ε 0 x) ∧
      (∀ x : Pos, 4*(N:ℝ)^(-5:ℝ) < ‖x‖ → nearPiece χ δ σ N ε 0 x = 0) ∧
      (∀ x : Pos, ‖nearPiece χ δ σ N ε 0 x‖ ≤ C*(coreRadius δ N)^(-2:ℝ)) := by
  obtain ⟨CF, hCF, hbF⟩ := homog_bound_unif (p := 1-σ) (unitInner_contDiffOn σ) (unitInner_homog σ)
  obtain ⟨CG, hCG, hbG⟩ := homog_bound_unif (p := -2) unitOuter_contDiffOn unitOuter_homog
  obtain ⟨Cχ, hCχ, hrad⟩ := radial_profile_bounds hχ
  have hσ1 : σ < 1 := by linarith
  refine ⟨CF + CG, by linarith, 2, fun N hN M m ε hd => ?_⟩
  have hNreal : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hε := hd.eps_pos
  have hc : 0 < coreRadius δ N := Real.rpow_pos_of_pos hNpos _
  have hR : 0 < radiusR δ N := Real.rpow_pos_of_pos hNpos _
  have hK : nearPiece χ δ σ N ε 0 =
      fun x => residualCut χ ε (radiusR δ N) x • coreForce (coreRadius δ N) σ x := by
    funext x
    simp [nearPiece, pcPiece, pcW, pcCut, residualCut]
  have hpt : ∀ x : Pos, nearPiece χ δ σ N ε 0 x =
      residualCut χ ε (radiusR δ N) x • coreForce (coreRadius δ N) σ x := fun x => congrFun hK x
  have hcε : Continuous (fun x : Pos => χ (‖x‖/ε)) := ((hrad ε hε).1).continuous
  have hcR : Continuous (fun x : Pos => χ (‖x‖/radiusR δ N)) := ((hrad _ hR).1).continuous
  have hgc : Continuous (fun x : Pos => residualCut χ ε (radiusR δ N) x) := hcε.mul hcR
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hK, continuous_iff_continuousAt]
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      exact hgc.continuousAt.smul (iface_coreForce_contAt_zero hc hσ hσ1 hbF)
    · exact hgc.continuousAt.smul (iface_coreForce_contAt_ne hc hx0)
  · intro x
    rw [hpt, hpt, iface_coreForce_neg hc x, smul_neg]
    simp only [residualCut, norm_neg]
  · intro x hx
    have h2 : 2 ≤ ‖x‖/ε := (le_div_iff₀ hε).mpr (by linarith [hd.eps_high])
    have h0 : residualCut χ ε (radiusR δ N) x = 0 := by
      simp only [residualCut, hχ.outer _ h2, zero_mul]
    rw [hpt, h0, zero_smul]
  · intro x
    rw [hpt, norm_smul, Real.norm_eq_abs, shell_rpow_neg_two hc]
    have hr1 : |χ (‖x‖/ε)| ≤ 1 := by
      have := hχ.range (‖x‖/ε)
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have hr2 : |χ (‖x‖/radiusR δ N)| ≤ 1 := by
      have := hχ.range (‖x‖/radiusR δ N)
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have habs : |residualCut χ ε (radiusR δ N) x| ≤ 1 := by
      simp only [residualCut, abs_mul]
      calc |χ (‖x‖/ε)| * |χ (‖x‖/radiusR δ N)| ≤ 1 * 1 :=
            mul_le_mul hr1 hr2 (abs_nonneg _) zero_le_one
        _ = 1 := by norm_num
    have hF := iface_coreForce_norm hc hσ hσ1 hCF hCG hbF hbG x
    calc |residualCut χ ε (radiusR δ N) x| * ‖coreForce (coreRadius δ N) σ x‖
        ≤ 1 * ((CF+CG)*((coreRadius δ N)^2)⁻¹) := mul_le_mul habs hF (norm_nonneg _) zero_le_one
      _ = (CF+CG)*((coreRadius δ N)^2)⁻¹ := one_mul _

end RepulsiveChaos
