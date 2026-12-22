module

public import CoulombCutoff.Long.S5Paths.PathsBootstrapExteriorAux
public import CoulombCutoff.Long.S5Paths.PathsBootstrapMotionAux

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open Classical

/-- One local bootstrap step. Its two cost coefficients depend only on the group size,
flow and force bounds; neither depends on the stopping threshold or on the particle count. -/
theorem pathsBootstrap_local_step {N m : ℕ} (pd : PathData N) (Z₀ : Config N)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hsol : IsClassicalVPSolution ω f)
    (hω : ω = 1 ∨ ω = -1) (hφ : IsVlasovCharacteristic ω f pd.φ)
    (hΦ : IsParticleFlow pd.Kε pd.Φ) (hχ : IsCutoffProfile pd.χ)
    {Λ Lip E a t ts b C₀ R K Δ : ℝ} (hΛ : 0 ≤ Λ) (hL : 1 ≤ Lip) (hK0 : 0 ≤ K)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ s u z - pd.φ s u z'‖ ≤ Lip * ‖z - z'‖)
    (hfield : ∀ s ∈ Set.Icc (0 : ℝ) pd.T, ∀ x y : Pos,
      ‖selfField ω f s x - selfField ω f s y‖ ≤ Λ * ‖x - y‖)
    (hstop : ∀ s ∈ Set.Icc a t, ∀ j,
      phaseDist (pd.Φ s Z₀ j) (pd.φ s 0 (Z₀ j)) ≤ E)
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ ts) (hts : ts ≤ pd.T) (hΔ : t-a ≤ Δ)
    (hK : IsCutoffKernel ω (cutoffScale pd.β N) C₀ pd.Kε)
    (hN : 0 < N) (hb : 0 < b) (hbη : b ≤ etaScale pd.β N) (hηE : etaScale pd.β N ≤ E)
    (hR : 128 * Lip * E ≤ R)
    (hcap : ∀ j, ((initialGraph Z₀ R).connectedComponentMk j).supp.ncard ≤ m)
    (hout : ∀ j, (∫ s in (0 : ℝ)..ts,
      ∑ k ∈ Finset.univ.filter (fun k => ¬ (initialGraph Z₀ R).Reachable j k),
        pathsBootstrapAbsNear pd.χ pd.Kε b (pd.Φ s Z₀) j k) ≤ etaScale pd.β N)
    (hfar : ∀ j, (∫ s in a..t, farError ω f pd.χ pd.Kε b s (pd.Φ s Z₀) j) ≤ etaScale pd.β N)
    (hg : ∀ r : ℕ, 1 ≤ r → r ≤ m → PathsBootstrapGroupBound (4 * max 1 |C₀|) K r)
    (i : Fin N) (hstart : phaseDist (pd.Φ a Z₀ i) (pd.φ a 0 (Z₀ i)) ≤ E / 2) :
    let M := (m : ℝ)
    let Kimp := (⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (16 * max 1 |C₀|)
    let K₀ := K + (2 * K + 1) * M * (2 + M * Kimp)
    let K₁ := 1 + (2 * K + 1) * M * (Λ * (1 + 256 * Lip^2 * M))
    phaseDist (pd.Φ t Z₀ i) (pd.φ t 0 (Z₀ i)) ≤ E / 2 + K₀ * etaScale pd.β N + K₁ * (Δ * E) := by
  classical
  dsimp only
  let η := etaScale pd.β N
  let ρ := 128 * Lip * E
  let M := (m : ℝ)
  let Kimp := (⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (16 * max 1 |C₀|)
  let Lerr := Λ * (1 + 256 * Lip^2 * M)
  let D := (2 + M * Kimp) * η + Lerr * (Δ * E)
  let S := ((initialGraph Z₀ ρ).connectedComponentMk i).supp
  let A := (Set.toFinite S).toFinset
  let u (s : ℝ) := selfField ω f s (pd.φ s 0 (Z₀ i)).1
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : 1 ≤ N := by omega
  have hη : 0 < η := by dsimp [η, etaScale, cutoffScale]; positivity
  have hE : 0 < E := hη.trans_le hηE
  have hL0 : 0 ≤ Lip := zero_le_one.trans hL
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hΔ0 : 0 ≤ Δ := (sub_nonneg.mpr hat).trans hΔ
  have hD : 0 ≤ D := by dsimp [D, M, Kimp, Lerr]; positivity
  obtain ⟨hi, hA, hreach⟩ := pathsBootstrap_group_labels Z₀ hR i (hcap i)
  have hc (j : Fin N) : Continuous (fun r => pd.Φ r Z₀ j) :=
    continuous_iff_continuousAt.2 (fun r => (hasDerivAt_pi.mp (hΦ.deriv Z₀ r) j).continuousAt)
  have hx (j : Fin N) : Continuous (fun r => (pd.Φ r Z₀ j).1) := continuous_fst.comp (hc j)
  have hu : Continuous u := by
    have hh : Continuous (fun s => pd.φ s 0 (Z₀ i)) :=
      continuous_iff_continuousAt.2 (fun s => (hφ.deriv 0 (Z₀ i) s).continuousAt)
    exact hsol.field_continuous.comp (continuous_id.prodMk (continuous_fst.comp hh))
  have hfarKernel : Continuous (farKernelLong pd.χ pd.Kε b) := by
    unfold farKernelLong
    exact hK.continuous.sub ((hχ.contDiff.continuous.comp
      ((continuous_const.mul continuous_norm).div_const b)).smul hK.continuous)
  have hExt (j : Fin N) (hj : j ∈ A) :
      (∫ s in a..t, ‖pathsBootstrapExternal pd.χ pd.Kε b A (pd.Φ s Z₀) j - u s‖) ≤ D := by
    let B (s : ℝ) := pathsBootstrapExternal pd.χ pd.Kε b A (pd.Φ s Z₀) j
    let G (s : ℝ) := ∑ k ∈ Finset.univ \ A, pathsBootstrapAbsNear pd.χ pd.Kε b (pd.Φ s Z₀) j k
    let F (s : ℝ) := farError ω f pd.χ pd.Kε b s (pd.Φ s Z₀) j
    let p (s : ℝ) := selfField ω f s (pd.Φ s Z₀ j).1
    let fb (s : ℝ) := (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase j,
      farKernelLong pd.χ pd.Kε b ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1)
    let gb (s : ℝ) := (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ \ A,
      (pd.Kε ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1) -
        farKernelLong pd.χ pd.Kε b ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1))
    have hfc : Continuous fb := (continuous_finsetSum _ (fun k _ =>
      hfarKernel.comp ((hx j).sub (hx k)))).const_smul ((N : ℝ)⁻¹)
    have hgc : Continuous gb := (continuous_finsetSum _ (fun k _ =>
      (hK.continuous.sub hfarKernel).comp ((hx j).sub (hx k)))).const_smul ((N : ℝ)⁻¹)
    have hpc : Continuous p := hsol.field_continuous.comp (continuous_id.prodMk (hx j))
    have hFc : Continuous F := (hfc.sub hpc).norm
    have hBc : Continuous B := hfc.add hgc
    have hGc : Continuous G := by
      exact continuous_finsetSum _ (fun k _ => continuous_const.mul
        (((hK.continuous.sub hfarKernel).comp ((hx j).sub (hx k))).norm))
    have hgnorm (s : ℝ) : ‖gb s‖ ≤ G s := by
      unfold gb G pathsBootstrapAbsNear
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
    have hjdist : phaseDist (Z₀ i) (Z₀ j) ≤ M * ρ :=
      pathsBootstrap_group_dist Z₀ hρ hR (hcap i) (hreach j hj)
    have hpbound (s : ℝ) (hs : s ∈ Set.Icc a t) : ‖p s - u s‖ ≤ Lerr * E := by
      have hst : s ∈ Set.Icc (0 : ℝ) pd.T := ⟨ha.trans hs.1, hs.2.trans (ht.trans hts)⟩
      have ht0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) pd.T := ⟨le_rfl, hst.1.trans hst.2⟩
      have hnear : ‖(pd.Φ s Z₀ j).1 - (pd.φ s 0 (Z₀ j)).1‖ ≤ E :=
        (le_add_of_nonneg_right (norm_nonneg _)).trans (hstop s hs j)
      have hspread : ‖(pd.φ s 0 (Z₀ j)).1 - (pd.φ s 0 (Z₀ i)).1‖ ≤
          2 * Lip * (M * ρ) := by
        have hh := multAux_flow_dist hLip hL0 hst ht0 (Z₀ i) (Z₀ j)
        rw [norm_sub_rev]
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans
          (hh.trans (mul_le_mul_of_nonneg_left hjdist (by positivity)))
      have hh := norm_sub_le ((pd.Φ s Z₀ j).1 - (pd.φ s 0 (Z₀ j)).1)
        ((pd.φ s 0 (Z₀ i)).1 - (pd.φ s 0 (Z₀ j)).1)
      rw [norm_sub_rev (pd.φ s 0 (Z₀ i)).1] at hh
      have hh' : ‖(pd.Φ s Z₀ j).1 - (pd.φ s 0 (Z₀ i)).1‖ ≤ E + 2 * Lip * (M * ρ) := by
        calc
          _ = ‖((pd.Φ s Z₀ j).1 - (pd.φ s 0 (Z₀ j)).1) -
              ((pd.φ s 0 (Z₀ i)).1 - (pd.φ s 0 (Z₀ j)).1)‖ := by congr 1; abel
          _ ≤ _ := hh.trans (add_le_add hnear hspread)
      exact ((hfield s hst _ _).trans (mul_le_mul_of_nonneg_left hh' hΛ)).trans_eq (by
        dsimp [Lerr, ρ]; ring)
    have hpoint (s : ℝ) (hs : s ∈ Set.Icc a t) : ‖B s - u s‖ ≤ F s + Lerr * E + G s := by
      calc
        _ = ‖(fb s - p s) + (p s - u s) + gb s‖ := by
          change ‖fb s + gb s - u s‖ = _
          congr 1
          abel
        _ ≤ _ := (norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (hpbound s hs))) (hgnorm s))
    have hGroupEq : (initialGraph Z₀ ρ).connectedComponentMk j = (initialGraph Z₀ ρ).connectedComponentMk i :=
      SimpleGraph.ConnectedComponent.sound (hreach j hj).symm
    have hGint : (∫ s in a..t, G s) ≤ (1 + M * Kimp) * η := by
      have hh := pathsBootstrap_exterior_impulse pd Z₀ hsol hω hφ hΦ hχ hΛ hL hLip
        hfield hstop ha hat ht hts hK hN hb hbη hηE hR j (hcap j) (hout j)
      have hAg : (Set.toFinite ((initialGraph Z₀ ρ).connectedComponentMk j).supp).toFinset = A := by
        ext k
        simp [A, S, hGroupEq]
      dsimp only at hh
      rw [hAg] at hh
      exact hh
    change (∫ s in a..t, ‖B s - u s‖) ≤ D
    calc
      _ ≤ ∫ s in a..t, F s + Lerr * E + G s :=
        intervalIntegral.integral_mono_on hat ((hBc.sub hu).norm.intervalIntegrable a t)
          (((hFc.add continuous_const).add hGc).intervalIntegrable a t) hpoint
      _ = (∫ s in a..t, F s) + (t-a) * (Lerr * E) + ∫ s in a..t, G s := by
        have hFi : IntervalIntegrable (fun s => F s + Lerr * E) volume a t :=
          (hFc.add continuous_const).intervalIntegrable a t
        rw [intervalIntegral.integral_add (f := fun s => F s + Lerr * E) (g := G) hFi
          (hGc.intervalIntegrable a t), intervalIntegral.integral_add
          (f := F) (g := fun _ => Lerr * E) (hFc.intervalIntegrable a t)
          (continuous_const.intervalIntegrable a t), intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ η + Δ * (Lerr * E) + (1 + M * Kimp) * η := add_le_add
        (add_le_add (hfar j) (mul_le_mul_of_nonneg_right hΔ (by dsimp [Lerr, M]; positivity))) hGint
      _ = D := by dsimp [D]; ring
  have hv := pathsBootstrap_velocity_step hsol hφ hχ hK hω hb hN1 hΦ Z₀ A hi hK0 hat
    (hg A.card (Finset.card_pos.mpr ⟨i, hi⟩) hA) hExt
  have hx := pathsBootstrap_position_step hφ hΦ Z₀ i hat (fun s hs => hstop s hs i)
  have hA' : A.card ≤ m := hA
  have hAD : (A.card : ℝ) * D ≤ M * D :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA') hD
  have hv' := hv.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hAD (by positivity : 0 ≤ 2 * K + 1)))
  have hx' := hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hΔ hE.le))
  unfold phaseDist at hstart ⊢
  change _ ≤ E / 2 + _ + _
  calc
    _ ≤ _ := add_le_add hx' hv'
    _ ≤ E / 2 + E * Δ + K * η + (2 * K + 1) * (M * D) := by linarith only [hstart]
    _ = _ := by dsimp [D, Lerr, M, Kimp, η]; ring

end CoulombCutoff
