module

public import VPFPChaos.Endgame.Arith
public import VPFPChaos.Stops.AngularProfile
public import VPFPChaos.Limit.Norms

/-! The occupation profile and its exact weighted-norm target. -/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Set
open scoped ENNReal
open VPFPChaos.Hierarchy (Dd rStarE)

/-- `q_y = (|u|² + y^{2δ})^{-1/2}`, `δ = 1/16` (companion L67). -/
noncomputable def qy (y : ℝ) (u : Pos) : ℝ := (‖u‖ ^ 2 + y ^ (2 * (1 / 16 : ℝ))) ^ (-(1 / 2 : ℝ))

/-- `U = ⟨u⟩ q_h (5h - z·u q_h)` (companion L69). -/
noncomputable def occU (h : ℝ) (z u : Pos) : ℝ := jb u * qy h u * (5 * h - inner ℝ z u * qy h u)

/-- `V = C_1 h q_r e^{β|u|²} Φ`, `Φ = angPhi` (the incoming test function of `lem:angular` with `d = K_0 h`; companion L70). -/
noncomputable def occV (a d σ r0 C1 β h : ℝ) (z u : Pos) : ℝ :=
  C1 * h * qy ‖z‖ u * Real.exp (β * ‖u‖ ^ 2) * angPhi a d σ r0 z u

/-- The cut-off `ψ`: smooth, nonincreasing, `= 1` up to `2`, `= 0` from `4` on (companion L71). -/
noncomputable def occCut (t : ℝ) : ℝ := Real.smoothTransition ((4 - t) / 2)

/-- `Ψ = ψ(r/h) U + (1 - ψ(r/h)) V` (companion L71). -/
noncomputable def occPsi (a d σ r0 C1 β h : ℝ) (z u : Pos) : ℝ :=
  occCut (‖z‖ / h) * occU h z u + (1 - occCut (‖z‖ / h)) * occV a d σ r0 C1 β h z u

/-- The reduced weighted `L^{p'}` integral of the norm `‖·‖_∘` of the companion (L33-40), for either sign: weight `e^{(-ε λ a/|z| - λ|u|²/2)/(p-1)}` on `|z| ≥ r_min` (`ε = -1`: `e^{λ a/r}`, as `starInt`; `ε = 1`: `e^{-λ a/r} ≤ 1`). -/
noncomputable def starIntE (ε rmin a lam : ℝ) (g : Pos → Pos → ℝ) : ℝ≥0∞ :=
  ∫⁻ q in {q : Phase | rmin ≤ ‖q.1‖}, ENNReal.ofReal (|g q.1 q.2| ^ (256 / 255 : ℝ) *
    Real.exp ((-ε * lam * a / ‖q.1‖ - lam * ‖q.2‖ ^ 2 / 2) / 255))

/-- **The occupation test function** (companion L58-151, eq. `(*)`: the one new analytic lemma of the note; gap G-E6, group O). For every sign `ε`, `c, σ, λ_0 > 0` with `2cλ_0 ≤ 1`, `0 < r_0 < 1/4`, there are `K_0, C_1, C` and `N_0` such that for `N ≥ N_0`,
`b ≤ h ≤ D` (`b = N^{-2/3}`, `D = N^{-3/8}`), `a = 2c/N`, `Ψ = occPsi a (K_0 h) σ r_0 C_1 (λ_0/(8p)) h` (with `Φ = angPhi` and `d = K_0 h`): `Ψ ≥ 0`, `Ψ` is smooth on `z ≠ 0`, and for `λ ∈ [λ_0/2, λ_0]`
`‖Ψ‖_∘ + ‖∇_uΨ‖_∘ + ‖(𝒟Ψ + ½⟨u⟩ 1_{r ≤ 2h})_+‖_∘ ≲ h³` (each `starIntE` of the three functions is `≤ (C h³)^{p'}`), the norm taken on `|z| ≥ r_* ` with `r_* = rStarE N ε`.
Proof (companion): inner part `r ≤ 4h`: `u·∇_z U = -⟨u⟩|u|² q_h²`, derivative bounds, the cut-off term has the favourable sign except for `|s| ≲ h^γ`; radial integrals `∫_0^{4h} r^{2-1/(p-1)}...` and the velocity integral give `C h^{3-4/p}[h^{1-3δ}(1+a/h²) + h^{γ-δ} + h^{3δ/p'}] ≲ h³`
(`a/h² ≲ h^{-1/2}`, each power gained `≥ 1/16 > 4/p`); outer part `2h ≤ r ≤ r_0`: the pointwise bounds `(𝒟Φ)_+ ≲ (1+|s|)r^{-7/8}G`, `|∇_uΦ| ≲ (1+|s|)r^{-1/2}G` of `lem:angular` with `d = K_0 h` (valid since `a^{23/10} ≲ d²`: the existing `AngularBounds` lemmas are stated for general `d`), `V ≥ U` on `2h ≤ r ≤ 4h`
for `K_0` then `C_1` large, and `∫ G^{p'} du_⊥ ≲ d^{2p'} r^{-3/(p-1)}(1+|s|)^{1/(p-1)}` (the angular lemma's integral for general `d`), giving `C (h d²)^{p'} ∫_0^{r_0} r^{-4/(p-1)}(r^{-15p'/16} + r^{-p'+δ}) dr ≲ h^{3p'}`; the exponents `244/255 < 1`, `260/255 - 1/16 < 1`.
Size: 400-600 lines (the angular lemma's three norms redone for `d = K_0 h` and the inner part). Real new content, not a rewording: `AngularStatement` itself (with `d = r_*√L`) is not enough. -/
def OccStar : Prop :=
  ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ c σ lam0 r0 : ℝ, 0 < c → 0 < σ → 0 < lam0 → 2 * c * lam0 ≤ 1 → 0 < r0 → r0 < 1 / 4 →
    ∃ (K0 C1 C : ℝ), 1 ≤ K0 ∧ 0 < C1 ∧ 0 < C ∧ ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → ∀ h : ℝ, bR N ≤ h → h ≤ Dd N →
      (∀ z u, 0 ≤ occPsi (2 * c / N) (K0 * h) σ r0 C1 (lam0 / (8 * 256)) h z u) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Phase => occPsi (2 * c / N) (K0 * h) σ r0 C1 (lam0 / (8 * 256)) h q.1 q.2) {q | q.1 ≠ 0} ∧
      ∀ lam ∈ Icc (lam0 / 2) lam0,
        starIntE ε (rStarE N ε) (2 * c / N) lam (occPsi (2 * c / N) (K0 * h) σ r0 C1 (lam0 / (8 * 256)) h)
            ≤ ENNReal.ofReal ((C * h ^ 3) ^ (256 / 255 : ℝ)) ∧
        starIntE ε (rStarE N ε) (2 * c / N) lam
            (fun z u => ‖gradient (fun u' => occPsi (2 * c / N) (K0 * h) σ r0 C1 (lam0 / (8 * 256)) h z u') u‖)
            ≤ ENNReal.ofReal ((C * h ^ 3) ^ (256 / 255 : ℝ)) ∧
        starIntE ε (rStarE N ε) (2 * c / N) lam
            (fun z u => max (pairOp ε (2 * c / N) σ (occPsi (2 * c / N) (K0 * h) σ r0 C1 (lam0 / (8 * 256)) h) z u
              + 1 / 2 * jb u * (if ‖z‖ ≤ 2 * h then 1 else 0)) 0)
            ≤ ENNReal.ofReal ((C * h ^ 3) ^ (256 / 255 : ℝ))

/-- The velocity smoothing factor is nonnegative and contracts the
radial velocity to the unit interval. -/
theorem occ_qy_nonneg_mul_le (y : ℝ) (hy0 : 0 ≤ y) (u : Pos) :
    0 ≤ qy y u ∧ ‖u‖ * qy y u ≤ 1 := by
  let d := ‖u‖ ^ 2 + y ^ (2 * (1 / 16 : ℝ))
  have hd : 0 ≤ d := add_nonneg (sq_nonneg _) (Real.rpow_nonneg hy0 _)
  have hs : ‖u‖ ≤ Real.sqrt d := by
    have h1 := Real.sq_sqrt hd
    have h2 : ‖u‖^2 ≤ d := le_add_of_nonneg_right (Real.rpow_nonneg hy0 _)
    nlinarith [Real.sqrt_nonneg d, norm_nonneg u]
  have heq : qy y u = (Real.sqrt d)⁻¹ := by
    change d ^ (-(1 / 2 : ℝ)) = _
    rw [Real.rpow_neg hd, Real.sqrt_eq_rpow]
  rw [heq]
  refine ⟨inv_nonneg.mpr (Real.sqrt_nonneg _),?_⟩
  by_cases hn : Real.sqrt d = 0
  · simp [hn]
  · rw [← div_eq_mul_inv, div_le_one (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hn))]
    exact hs

/-- The cutoff is identically one on the inner part of the shell. -/
theorem occCut_eq_one {t : ℝ} (ht : t ≤ 2) : occCut t = 1 := by
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- The cutoff vanishes beyond the outer edge of the interpolation. -/
theorem occCut_eq_zero {t : ℝ} (ht : 4 ≤ t) : occCut t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The interpolated test is nonnegative, including at the totalized
value at the collision position. -/
theorem occPsi_nonneg {a d σ r0 C1 β h : ℝ} (hσ : 0 ≤ σ) (hd : d ≠ 0)
    (hC1 : 0 ≤ C1) (hh : 0 < h) (z u : Pos) :
    0 ≤ occPsi a d σ r0 C1 β h z u := by
  have hu (hr : ‖z‖ ≤ 4*h) : 0 ≤ occU h z u := by
    obtain ⟨hq,hq1⟩ := occ_qy_nonneg_mul_le h hh.le u
    have hc : inner ℝ z u ≤ ‖z‖ * ‖u‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hc' : inner ℝ z u * qy h u ≤ ‖z‖ := by
      calc
        _ ≤ (‖z‖ * ‖u‖) * qy h u := mul_le_mul_of_nonneg_right hc hq
        _ ≤ ‖z‖ := by
          rw [mul_assoc]
          exact mul_le_of_le_one_right (norm_nonneg _) hq1
    have hrest : 0 ≤ 5*h - inner ℝ z u * qy h u := by linarith
    exact mul_nonneg (mul_nonneg (jb_pos _).le hq) hrest
  have hc0 : 0 ≤ occCut (‖z‖/h) := Real.smoothTransition.nonneg _
  have hc1 : 0 ≤ 1 - occCut (‖z‖/h) := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  by_cases hz : z = 0
  · subst z
    have he : occCut (‖(0 : Pos)‖ / h) = 1 := occCut_eq_one (by simp)
    simpa only [occPsi, he, one_mul, sub_self, zero_mul, add_zero] using
      hu (by simpa only [norm_zero] using (show 0 ≤ 4*h by positivity))
  · have hv : 0 ≤ occV a d σ r0 C1 β h z u := by
      have hq := (occ_qy_nonneg_mul_le ‖z‖ (norm_nonneg z) u).1
      have hp := (angPhi_mem (a := a) (r0 := r0) hσ hd z u hz).1
      unfold occV
      positivity
    unfold occPsi
    apply add_nonneg _ (mul_nonneg hc1 hv)
    by_cases hr : ‖z‖ ≤ 4*h
    · exact mul_nonneg hc0 (hu hr)
    · have hcut : occCut (‖z‖/h) = 0 := occCut_eq_zero ((le_div_iff₀ hh).2 (le_of_not_ge hr))
      simp [hcut]

/-- The test vanishes outside the larger of the inner cutoff radius and
the angular radial cutoff. -/
theorem occPsi_eq_zero {a d σ r0 C1 β h : ℝ} (hh : 0 < h) (hr0 : 0 < r0)
    {z u : Pos} (h4 : 4*h ≤ ‖z‖) (hr : r0 ≤ ‖z‖) :
    occPsi a d σ r0 C1 β h z u = 0 := by
  simp [occPsi, occV, occCut_eq_zero ((le_div_iff₀ hh).2 h4), angPhi_eq_zero hr0 z u hr]

/-- The interpolated occupation test is smooth away from collision. -/
theorem occPsi_contDiffOn {a d σ r0 C1 β h : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hd : d ≠ 0) (hr0 : r0 ≠ 0) (hh : 0 < h) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Phase => occPsi a d σ r0 C1 β h q.1 q.2) {q | q.1 ≠ 0} := by
  have hr (q : Phase) (hq : q.1 ≠ 0) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Phase => ‖y.1‖) q :=
    contDiff_fst.contDiffAt.norm ℝ hq
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun y : Phase => ‖y.2‖^2) :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  have hj : ContDiff ℝ (⊤ : ℕ∞) (fun y : Phase => jb y.2) := by
    unfold jb
    exact (contDiff_const.add hs).sqrt (fun _ => ne_of_gt (by positivity))
  have hS : IsOpen {q : Phase | q.1 ≠ 0} :=
    isOpen_ne_fun continuous_fst continuous_const
  have hP := angPhi_contDiffOn ha hσ hd hr0
  intro q hq
  have hq' : q.1 ≠ 0 := hq
  have hnr := norm_pos_iff.mpr hq'
  have hcut : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Phase => occCut (‖y.1‖/h)) q :=
    Real.smoothTransition.contDiff.contDiffAt.comp q
      ((contDiffAt_const.sub ((hr q hq').div_const h)).div_const 2)
  have hy : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Phase => qy h y.2) q := by
    unfold qy
    exact (hs.contDiffAt.add contDiffAt_const).rpow_const_of_ne
      (ne_of_gt (by have := Real.rpow_pos_of_pos hh (2 * (1 / 16 : ℝ)); positivity))
  have hz : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Phase => qy ‖y.1‖ y.2) q := by
    unfold qy
    have hc := (hr q hq').rpow_const_of_ne (p := (2*(1/16 : ℝ))) hnr.ne'
    exact (hs.contDiffAt.add hc).rpow_const_of_ne
      (ne_of_gt (by have := Real.rpow_pos_of_pos hnr (2 * (1 / 16 : ℝ)); positivity))
  have hU : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Phase => occU h y.1 y.2) q := by
    unfold occU
    exact (hj.contDiffAt.mul hy).mul
      (contDiffAt_const.sub ((contDiffAt_fst.inner ℝ contDiffAt_snd).mul hy))
  have hV : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Phase => occV a d σ r0 C1 β h y.1 y.2) q := by
    unfold occV
    have he : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Phase => β * ‖y.2‖^2) q :=
      contDiffAt_const.mul hs.contDiffAt
    exact (((contDiffAt_const.mul hz).mul he.exp).mul
      ((hP q hq).contDiffAt (hS.mem_nhds hq)))
  exact ((hcut.mul hU).add ((contDiffAt_const.sub hcut).mul hV)).contDiffWithinAt

end VPFPChaos
