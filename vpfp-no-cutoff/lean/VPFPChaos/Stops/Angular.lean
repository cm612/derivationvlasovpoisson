module

public import VPFPChaos.Stops.AngularNorm
public import VPFPChaos.Stops.AngularProfile

/-!
# The incoming test function: proof of `lem:angular` (`angular_holds`)

`VPFP-rev1.tex` L596-603. The test function is `Φ = angPhi (2c/N) (dStar N) σ r0`
(`AngularProfile.lean`). Its smoothness on `z ≠ 0`, its range `[0,1]`, its support in
`|z| ≤ r0`, and the first-approach lower bound are proved here. The three weighted norms are bounded
by `starInt_le_of_bound` (`AngularNorm.lean`), using the pointwise bounds of `angBounds_pointwise`
(`AngularBounds.lean`). The constant `C` does not depend on `M` or `N`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Real
open scoped ENNReal

/-- The profile vanishes at `z = 0`, with value `1` (the cut-off, incoming cut-off and `F` all
equal one there). -/
lemma angPhi_zero_val {a d σ r0 : ℝ} (hd : d ≠ 0) (hr0 : 0 < r0) (u : Pos) :
    angPhi a d σ r0 0 u = 1 := by
  have hΘ : angTheta d σ 0 0 = d ^ 2 := by unfold angTheta; simp
  have hF : angF d σ 0 0 0 = 1 := by
    unfold angF; rw [hΘ]; simp [hd]
  have hC : angChi r0 0 = 1 := by
    unfold angChi
    have e1 : (2 * (0 : ℝ) - r0) / r0 = -1 := by
      rw [mul_zero, zero_sub, div_eq_iff hr0.ne']; ring
    rw [e1, Real.smoothTransition.zero_of_nonpos (by norm_num)]; ring
  have hE : angEta 0 = 1 := by
    unfold angEta
    rw [zero_add, Real.smoothTransition.one_of_one_le (by norm_num)]
  have hs : (-inner ℝ (0 : Pos) u / ‖(0 : Pos)‖) = 0 := by simp
  have hq : ‖(0 : Pos)‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ (0 : Pos) u) ^ 2 = 0 := by simp
  unfold angPhi angPsi
  rw [hs, hq, norm_zero, zero_div, hC, hE, hF]
  norm_num

/-- The `u`-gradient of the profile vanishes once `|z| > r0`. -/
lemma grad_u_outer_zero (a d σ r0 : ℝ) (hr0 : 0 < r0) (z u : Pos) (h : r0 < ‖z‖) :
    gradient (fun u' : Pos => angPhi a d σ r0 z u') u = 0 := by
  have hf : (fun u' : Pos => angPhi a d σ r0 z u') = fun _ => (0 : ℝ) :=
    funext fun u' => angPhi_eq_zero hr0 z u' (le_of_lt h)
  rw [hf]
  simp [gradient]

/-- The `u`-Laplacian of the profile vanishes once `|z| > r0`. -/
lemma lap_u_outer_zero (a d σ r0 : ℝ) (hr0 : 0 < r0) (z u : Pos) (h : r0 < ‖z‖) :
    Laplacian.laplacian (fun u' : Pos => angPhi a d σ r0 z u') u = 0 := by
  have hf : (fun u' : Pos => angPhi a d σ r0 z u') = fun _ => (0 : ℝ) :=
    funext fun u' => angPhi_eq_zero hr0 z u' (le_of_lt h)
  rw [hf]
  simp only [InnerProductSpace.laplacian_const]
  rfl

/-- The operator `𝒟` applied to the profile vanishes once `|z| > r0`. -/
lemma pairOp_outer_zero (ε a σ d r0 : ℝ) (hr0 : 0 < r0) (z u : Pos) (h : r0 < ‖z‖) :
    pairOp ε a σ (angPhi a d σ r0) z u = 0 := by
  have hev : (fun z' : Pos => angPhi a d σ r0 z' u) =ᶠ[nhds z] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with z' hz'
    exact angPhi_eq_zero hr0 z' u (le_of_lt hz')
  have h1 : gradient (fun z' : Pos => angPhi a d σ r0 z' u) z = 0 := by
    unfold gradient
    rw [hev.fderiv_eq]
    simp
  unfold pairOp
  rw [h1, grad_u_outer_zero a d σ r0 hr0 z u h, lap_u_outer_zero a d σ r0 hr0 z u h]
  simp

/-- The angular factor `1 + |s|` and the radial factor `(r^{7/8})^{-1}` are at least one on the
shell `0 < r ≤ 1`. -/
lemma one_le_inv_rpow_seven_eighths {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    1 ≤ (r ^ (7 / 8 : ℝ))⁻¹ := by
  have h1 : r ^ (7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hr.le hr1 (by norm_num)
  have h2 : 0 < r ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos hr _
  exact (one_le_inv₀ h2).mpr h1

/-- The Gaussian-type factor `angGbd` is nonnegative. -/
lemma angGbd_nonneg {d σ r s q : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) :
    0 ≤ angGbd d σ r s q := by
  unfold angGbd
  have hΘ := angTheta_pos hr hσ hd (s := s)
  exact mul_nonneg (div_nonneg (sq_nonneg _) hΘ.le) (Real.exp_pos _).le

/-- Absolute value bound with a constant enlarged from `C` to `K`. -/
lemma abs_le_of_le_mul {v C K A B G : ℝ} (hCK : C ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hv0 : 0 ≤ v) (hv : v ≤ C * A * B * G) : |v| ≤ K * A * B * G := by
  rw [abs_of_nonneg hv0]
  refine hv.trans ?_
  gcongr

/-- The bound `v ≤ G` with `1 ≤ K A B` gives the enlarged bound. -/
lemma le_K_of_le {v K A B G : ℝ} (hK : 1 ≤ K) (hA : 1 ≤ A) (hB : 1 ≤ B) (hG : 0 ≤ G)
    (hv0 : 0 ≤ v) (hv : v ≤ G) : |v| ≤ K * A * B * G := by
  rw [abs_of_nonneg hv0]
  have h1 : 1 ≤ K * A * B := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hA) hB
  exact hv.trans (le_mul_of_one_le_left hG h1)

/-- The inequality `8σ r³/(3 r^γ) ≤ r² L` on the shell, under `8σ ≤ 3L`. -/
lemma theta_le_aux {σ r L : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hL : 8 * σ ≤ 3 * L)
    (hL0 : 0 ≤ L) : 8 * σ * r ^ 3 / (3 * r ^ angGamma) ≤ r ^ 2 * L := by
  have hγ : 0 < r ^ angGamma := Real.rpow_pos_of_pos hr _
  have hγ1 : angGamma ≤ 1 := by unfold angGamma; norm_num
  have hrt : r ^ (1 : ℝ) ≤ r ^ angGamma := Real.rpow_le_rpow_of_exponent_ge hr hr1 hγ1
  rw [Real.rpow_one] at hrt
  rw [div_le_iff₀ (by positivity)]
  have h1 : 8 * σ * r ^ 3 ≤ 3 * L * r ^ 3 := mul_le_mul_of_nonneg_right hL (by positivity)
  have h2 : r ^ 3 ≤ r ^ 2 * r ^ angGamma := by
    have e : r ^ 3 = r ^ 2 * r := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left hrt (by positivity)
  have h3 : 3 * L * r ^ 3 ≤ 3 * L * (r ^ 2 * r ^ angGamma) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith [h1, h3]

/-- For `N` with `2/r0 ≤ N` and `N ≥ 3`, `r_* ≤ r0/2`. -/
lemma rStar_le_half {N : ℕ} {r0 : ℝ} (hr0 : 0 < r0) (hN : 3 ≤ N) (hNr : 2 / r0 ≤ (N : ℝ)) :
    rStar N ≤ r0 / 2 := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ logN N := by
    unfold logN
    rw [Real.le_log_iff_exp_le hNpos]
    linarith [Real.exp_one_lt_three]
  have key : 2 ≤ (N : ℝ) * r0 := by
    rw [div_le_iff₀ hr0] at hNr; linarith
  have hNL : (N : ℝ) ≤ N * logN N := le_mul_of_one_le_right hNpos.le hL1
  have h2 := mul_le_mul_of_nonneg_left hNL (by positivity : (0 : ℝ) ≤ r0 / 2)
  unfold rStar
  rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
  nlinarith [h2, key]

/-- Choice of `N₀`: for `N ≥ N₀`, `N ≥ 3`, `log N ≥ 8σ/3` and `2/r0 ≤ N`. -/
lemma exists_N0 (σ r0 : ℝ) : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    3 ≤ N ∧ 8 * σ / 3 ≤ logN N ∧ 2 / r0 ≤ (N : ℝ) := by
  refine ⟨⌈max 3 (max (Real.exp (8 * σ / 3)) (2 / r0))⌉₊, ?_, fun N hN => ?_⟩
  · have h : (3 : ℝ) ≤ ⌈max 3 (max (Real.exp (8 * σ / 3)) (2 / r0))⌉₊ :=
      le_trans (le_max_left _ _) (Nat.le_ceil _)
    exact_mod_cast h
  · have hx : max 3 (max (Real.exp (8 * σ / 3)) (2 / r0)) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
    have hN3 : 3 ≤ N := by
      have : (3 : ℝ) ≤ N := le_trans (le_max_left _ _) hx
      exact_mod_cast this
    have hNpos : (0 : ℝ) < N := by
      have : (3 : ℝ) ≤ N := le_trans (le_max_left _ _) hx
      linarith
    have hexp : Real.exp (8 * σ / 3) ≤ N :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hx)
    have h2 : 2 / r0 ≤ (N : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
    refine ⟨hN3, ?_, h2⟩
    unfold logN
    exact (Real.le_log_iff_exp_le hNpos).mpr hexp

/-- Lower bound at the first approach: `|z| = r_*`, `z·u ≤ 0`, `|u| ≤ 2M√L`. -/
lemma angPhi_first_approach {c σ r0 M : ℝ} {N : ℕ} (hN : 3 ≤ N) (hσ : 0 ≤ σ) (hr0 : 0 < r0)
    (hr0' : r0 < 1 / 4) (hNr : rStar N ≤ r0 / 2) (hLσ : 8 * σ / 3 ≤ logN N) (z u : Pos)
    (hz : ‖z‖ = rStar N) (hin : inner ℝ z u ≤ 0) (hu : ‖u‖ ≤ 2 * M * Real.sqrt (logN N)) :
    Real.exp (-4 * M ^ 2) / 2 ≤ angPhi (2 * c / (N : ℝ)) (dStar N) σ r0 z u := by
  have hr : 0 < rStar N := rStar_pos hN
  have hd : 0 < dStar N := dStar_pos hN
  have hL0 : 0 ≤ logN N := (logN_pos hN).le
  have hr1 : rStar N ≤ 1 := by linarith
  have hdsq : dStar N ^ 2 = rStar N ^ 2 * logN N := by
    unfold dStar; rw [mul_pow, Real.sq_sqrt hL0]
  have hθ := theta_le_aux hr hr1 (by linarith : 8 * σ ≤ 3 * logN N) hL0
  have hu2 : ‖u‖ ^ 2 ≤ 4 * M ^ 2 * logN N := by
    have h := pow_le_pow_left₀ (norm_nonneg u) hu 2
    calc ‖u‖ ^ 2 ≤ (2 * M * Real.sqrt (logN N)) ^ 2 := h
      _ = 4 * M ^ 2 * logN N := by rw [mul_pow, mul_pow, Real.sq_sqrt hL0]; ring
  have hq0 : 0 ≤ ‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2 := angQ_nonneg z u
  rw [hz] at hq0
  have hqle : rStar N ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2 ≤ rStar N ^ 2 * (4 * M ^ 2 * logN N) := by
    have h := mul_le_mul_of_nonneg_left hu2 (sq_nonneg (rStar N))
    linarith [sq_nonneg (inner ℝ z u), h]
  have hqM : rStar N ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2 ≤ 4 * M ^ 2 * dStar N ^ 2 := by
    rw [hdsq]; linarith [hqle]
  have hθ' : 8 * σ * (rStar N) ^ 3 / (3 * (rStar N) ^ angGamma) ≤ dStar N ^ 2 := by
    rw [hdsq]; exact hθ
  unfold angPhi
  rw [hz]
  exact angPsi_lower hd hσ hr hNr hr0 (div_nonneg (neg_nonneg.mpr hin) hr.le) hq0 hqM hθ'

/-- **Lemma `lem:angular`** (L596-603). -/
theorem angular_holds : AngularStatement := by
  intro ε hε c σ lam₀ r₀ hc hσ hl0 hcl hr0 hr0'
  obtain ⟨Cpw, hCpw0, hCpw⟩ := angBounds_pointwise hc hσ hr0 hr0'
  obtain ⟨C, hC0, hC⟩ := starInt_le_of_bound (K := max 1 Cpw) hc hσ hl0 hcl hr0 hr0'
    (le_max_of_le_left zero_le_one)
  have hεabs : |ε| ≤ 1 := by
    rcases hε with h | h <;> rw [h] <;> norm_num
  refine ⟨C, hC0, fun M hM => ?_⟩
  obtain ⟨N₀, hN₀3, hN₀⟩ := exists_N0 σ r₀
  refine ⟨N₀, hN₀3, fun N hNN => ?_⟩
  obtain ⟨hN3, hLσ, hNr2⟩ := hN₀ N hNN
  have hNpos : (0 : ℝ) < N := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    linarith
  have hd : dStar N ≠ 0 := (dStar_pos hN3).ne'
  have ha : 0 < 2 * c / (N : ℝ) := div_pos (by linarith) hNpos
  have hrhalf : rStar N ≤ r₀ / 2 := rStar_le_half hr0 hN3 hNr2
  -- the three pointwise bounds on the shell, for the constant `K = max 1 Cpw`
  have hK1 : (1 : ℝ) ≤ max 1 Cpw := le_max_left _ _
  have hCK : Cpw ≤ max 1 Cpw := le_max_right _ _
  have hshell : ∀ z : Pos, rStar N ≤ ‖z‖ → z ≠ 0 := fun z hlo h0 => by
    rw [h0, norm_zero] at hlo
    linarith [rStar_pos hN3]
  have hA : ∀ z u : Pos, 1 ≤ 1 + |-inner ℝ z u / ‖z‖| := fun z u => by
    linarith [abs_nonneg (-inner ℝ z u / ‖z‖)]
  have hB : ∀ z : Pos, rStar N ≤ ‖z‖ → ‖z‖ ≤ r₀ → 1 ≤ (‖z‖ ^ (7 / 8 : ℝ))⁻¹ := by
    intro z hlo hhi
    exact one_le_inv_rpow_seven_eighths (norm_pos_iff.mpr (hshell z hlo)) (by linarith)
  have hhΦ : ∀ z u : Pos, rStar N ≤ ‖z‖ → ‖z‖ ≤ r₀ →
      |angPhi (2 * c / (N : ℝ)) (dStar N) σ r₀ z u| ≤
        max 1 Cpw * (1 + |-inner ℝ z u / ‖z‖|) * ((‖z‖ ^ (7 / 8 : ℝ))⁻¹) *
          angGbd (dStar N) σ ‖z‖ (-inner ℝ z u / ‖z‖) (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) := by
    intro z u hlo hhi
    have hz0 := hshell z hlo
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    exact le_K_of_le hK1 (hA z u) (hB z hlo hhi) (angGbd_nonneg hnz hσ.le hd)
      (angPhi_mem hσ.le hd z u hz0).1 (hCpw N hN3 z u hz0 hhi).1
  have hhM : ∀ z u : Pos, rStar N ≤ ‖z‖ → ‖z‖ ≤ r₀ →
      |max (pairOp ε (2 * c / (N : ℝ)) σ (angPhi (2 * c / (N : ℝ)) (dStar N) σ r₀) z u) 0| ≤
        max 1 Cpw * (1 + |-inner ℝ z u / ‖z‖|) * ((‖z‖ ^ (7 / 8 : ℝ))⁻¹) *
          angGbd (dStar N) σ ‖z‖ (-inner ℝ z u / ‖z‖) (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) := by
    intro z u hlo hhi
    have hz0 := hshell z hlo
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    exact abs_le_of_le_mul hCK (by positivity) (by positivity) (angGbd_nonneg hnz hσ.le hd)
      (le_max_right _ _) ((hCpw N hN3 z u hz0 hhi).2.1 ε hεabs)
  have hhG : ∀ z u : Pos, rStar N ≤ ‖z‖ → ‖z‖ ≤ r₀ →
      |‖gradient (fun y => angPhi (2 * c / (N : ℝ)) (dStar N) σ r₀ z y) u‖| ≤
        max 1 Cpw * (1 + |-inner ℝ z u / ‖z‖|) * ((‖z‖ ^ (7 / 8 : ℝ))⁻¹) *
          angGbd (dStar N) σ ‖z‖ (-inner ℝ z u / ‖z‖) (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) := by
    intro z u hlo hhi
    have hz0 := hshell z hlo
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    exact abs_le_of_le_mul hCK (by positivity) (by positivity) (angGbd_nonneg hnz hσ.le hd)
      (norm_nonneg _) ((hCpw N hN3 z u hz0 hhi).2.2)
  have hzΦ : ∀ z u : Pos, r₀ < ‖z‖ → angPhi (2 * c / (N : ℝ)) (dStar N) σ r₀ z u = 0 :=
    fun z u h => angPhi_eq_zero hr0 z u h.le
  have hzM : ∀ z u : Pos, r₀ < ‖z‖ →
      max (pairOp ε (2 * c / (N : ℝ)) σ (angPhi (2 * c / (N : ℝ)) (dStar N) σ r₀) z u) 0 = 0 := by
    intro z u h
    rw [pairOp_outer_zero ε (2 * c / (N : ℝ)) σ (dStar N) r₀ hr0 z u h]
    simp
  have hzG : ∀ z u : Pos, r₀ < ‖z‖ →
      ‖gradient (fun y => angPhi (2 * c / (N : ℝ)) (dStar N) σ r₀ z y) u‖ = 0 := by
    intro z u h
    rw [grad_u_outer_zero _ _ _ _ hr0 z u h, norm_zero]
  have sΦ := hC N hN3 (fun z u => angPhi (2 * c / (N : ℝ)) (dStar N) σ r₀ z u) hhΦ hzΦ
  have sM := hC N hN3 (fun z u => max (pairOp ε (2 * c / (N : ℝ)) σ
    (angPhi (2 * c / (N : ℝ)) (dStar N) σ r₀) z u) 0) hhM hzM
  have sG := hC N hN3 (fun z u => ‖gradient (fun y => angPhi (2 * c / (N : ℝ)) (dStar N) σ r₀ z y) u‖)
    hhG hzG
  refine ⟨angPhi (2 * c / (N : ℝ)) (dStar N) σ r₀, angPhi_contDiffOn ha hσ hd hr0.ne', ?_, ?_, ?_, ?_⟩
  · intro z u
    by_cases hz : z = 0
    · rw [hz, angPhi_zero_val hd hr0]; norm_num
    · exact angPhi_mem hσ.le hd z u hz
  · intro z u hz
    exact angPhi_eq_zero hr0 z u hz.le
  · intro lam hlam
    exact ⟨sΦ lam hlam, sM lam hlam, sG lam hlam⟩
  · intro z u hz hin hu
    exact angPhi_first_approach hN3 hσ.le hr0 hr0' hrhalf hLσ z u hz hin hu

end VPFPChaos
