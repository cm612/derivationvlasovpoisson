module

public import VPFPChaos.Infra.ODE.RegFlow
public import VPFPChaos.Infra.ODE.RegKernel
public import VPFPChaos.Infra.ODE.Uniqueness
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Measurability of the path map through the regularised flow

For a separated configuration the regularised kernel `regKernel` equals the true kernel, so the
regularised force `forceReg` equals the particle force there. Hence a separated particle solution
is a regularised solution, and conversely. This gives the two facts behind the measurability of
the path map: a regularised solution that is separated on `[0,T]` is a particle solution on
`[0,T]` (and then `T < lifetime`), and a particle solution on `[0,T]` is separated by a uniform
margin, hence equal to a regularised solution for some `ρ = 1/(n+1)`.

Main declarations: `IsSep`, `isSep_iff_perDist`, `forceReg`, `forceReg_eq_force`,
`forceReg_lipschitz`, `exists_margin`, `exists_extension`, `regSol_isParticleSol`,
`lt_lifetime_of_sep`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal

variable {N : ℕ}

/-- Strict separation in the blueprint form: `ρ < ‖x_i - x_j - y‖` for all periods `y`. -/
def IsSep (I : Interaction) (ρ : ℝ) (z : Config N) : Prop :=
  ∀ i j, i ≠ j → ∀ y ∈ I.geom.periods, ρ < ‖(z i).1 - (z j).1 - y‖

/-- Strict separation is equivalent to `ρ < perDist` for every pair (the infimum over the closed
set of periods is attained). -/
theorem isSep_iff_perDist (I : Interaction) (ρ : ℝ) (z : Config N) :
    IsSep I ρ z ↔ ∀ i j, i ≠ j → ρ < perDist I ((z i).1 - (z j).1) := by
  constructor
  · intro h i j hij
    obtain ⟨y, hy, hd⟩ := (isClosed_periods I.geom).exists_infDist_eq_dist
      (periods_nonempty I) ((z i).1 - (z j).1)
    unfold perDist
    rw [hd, dist_eq_norm]
    exact h i j hij y hy
  · intro h i j hij y hy
    have h1 := h i j hij
    have h2 : perDist I ((z i).1 - (z j).1) ≤ ‖(z i).1 - (z j).1 - y‖ := by
      unfold perDist
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hy
    linarith

/-- The regularised mean-field force `(1/N) ∑_{j ≠ i} Kt_ρ(x_i - x_j)`. -/
noncomputable def forceReg (I : Interaction) (N : ℕ) (ρ : ℝ) (z : Config N) (i : Fin N) : Pos :=
  ((N : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, regKernel I ρ ((z i).1 - (z j).1)

/-- On a separated configuration the regularised force is the particle force. -/
theorem forceReg_eq_force (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ) {z : Config N}
    (h : ∀ i j, i ≠ j → ρ < perDist I ((z i).1 - (z j).1)) (i : Fin N) :
    forceReg I N ρ z i = force I N z i := by
  unfold forceReg force
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  exact (regKernel_isRegKernel I hρ).eq_off _ (fun y hy => le_perDist_iff.1 (h i j hij).le y hy)

/-- The regularised force depends only on the positions. -/
theorem forceReg_congr_pos (I : Interaction) (ρ : ℝ) {z z' : Config N}
    (h : ∀ j, (z j).1 = (z' j).1) : forceReg I N ρ z = forceReg I N ρ z' := by
  funext i
  simp only [forceReg, h]

/-- The regularised force is globally Lipschitz on the configuration space. -/
theorem forceReg_lipschitz (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ L : ℝ≥0, LipschitzWith L (forceReg I N ρ) := by
  obtain ⟨Lk, hLk⟩ := (regKernel_isRegKernel I hρ).lip
  refine ⟨Lk * 2, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
  have hd0 : (0 : ℝ) ≤ dist z z' := dist_nonneg
  have hLk0 : (0 : ℝ) ≤ (Lk : ℝ) := NNReal.coe_nonneg _
  have hpos : ∀ i, dist (z i).1 (z' i).1 ≤ dist z z' := fun i => by
    have h1 : dist (z i).1 (z' i).1 ≤ dist (z i) (z' i) := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    exact le_trans h1 (dist_le_pi_dist z z' i)
  refine (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) hd0)).2 (fun i => ?_)
  unfold forceReg
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      dist (regKernel I ρ ((z i).1 - (z j).1)) (regKernel I ρ ((z' i).1 - (z' j).1))
        ≤ (Lk : ℝ) * (2 * dist z z') := fun j _ => by
    refine le_trans (hLk.dist_le_mul _ _) (mul_le_mul_of_nonneg_left ?_ hLk0)
    refine le_trans (dist_sub_sub_le' _ _ _ _) ?_
    linarith [hpos i, hpos j]
  have hsum : dist (∑ j ∈ Finset.univ.erase i, regKernel I ρ ((z i).1 - (z j).1))
      (∑ j ∈ Finset.univ.erase i, regKernel I ρ ((z' i).1 - (z' j).1))
      ≤ ((Finset.univ.erase i).card : ℝ) * ((Lk : ℝ) * (2 * dist z z')) := by
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.univ.erase i, (regKernel I ρ ((z i).1 - (z j).1) -
            regKernel I ρ ((z' i).1 - (z' j).1))‖
        ≤ ∑ j ∈ Finset.univ.erase i, ‖regKernel I ρ ((z i).1 - (z j).1) -
            regKernel I ρ ((z' i).1 - (z' j).1)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i, dist (regKernel I ρ ((z i).1 - (z j).1))
            (regKernel I ρ ((z' i).1 - (z' j).1)) := by
          simp only [dist_eq_norm]
      _ ≤ ∑ j ∈ Finset.univ.erase i, (Lk : ℝ) * (2 * dist z z') :=
          Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase i).card : ℝ) * ((Lk : ℝ) * (2 * dist z z')) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hX : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg N)
  have hN : (N : ℝ)⁻¹ * (N : ℝ) ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos'
    · subst h0; simp
    · exact le_of_eq (inv_mul_cancel₀ (Nat.cast_pos.2 hpos').ne')
  have hXc : (N : ℝ)⁻¹ * ((Finset.univ.erase i).card : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hcard hX).trans hN
  have hQ : (0 : ℝ) ≤ (Lk : ℝ) * (2 * dist z z') := by positivity
  calc (N : ℝ)⁻¹ * dist (∑ j ∈ Finset.univ.erase i, regKernel I ρ ((z i).1 - (z j).1))
          (∑ j ∈ Finset.univ.erase i, regKernel I ρ ((z' i).1 - (z' j).1))
      ≤ (N : ℝ)⁻¹ * (((Finset.univ.erase i).card : ℝ) * ((Lk : ℝ) * (2 * dist z z'))) :=
        mul_le_mul_of_nonneg_left hsum hX
    _ = ((N : ℝ)⁻¹ * ((Finset.univ.erase i).card : ℝ)) * ((Lk : ℝ) * (2 * dist z z')) := by ring
    _ ≤ 1 * ((Lk : ℝ) * (2 * dist z z')) := mul_le_mul_of_nonneg_right hXc hQ
    _ = ((Lk * 2 : ℝ≥0) : ℝ) * dist z z' := by push_cast; ring

/-- A continuous separated path on `[0,T]` has a uniform margin `ρ + 1/(k+1)` for some `k`. -/
theorem exists_margin (I : Interaction) {Z : ℝ → Config N} {T ρ : ℝ} (hT : 0 ≤ T)
    (hZ : ContinuousOn Z (Icc 0 T))
    (h : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ρ < perDist I ((Z t i).1 - (Z t j).1)) :
    ∃ k : ℕ, ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j →
      ρ + 1 / ((k : ℝ) + 1) ≤ perDist I ((Z t i).1 - (Z t j).1) := by
  have hne : (Icc (0 : ℝ) T).Nonempty := nonempty_Icc.2 hT
  have hpair : ∀ i j : Fin N, ∃ e : ℝ, 0 < e ∧ ∀ t ∈ Icc (0 : ℝ) T, i ≠ j →
      ρ + e ≤ perDist I ((Z t i).1 - (Z t j).1) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun t _ h' => absurd hij h'⟩
    · have hcont : Continuous (fun z : Config N => perDist I ((z i).1 - (z j).1)) :=
        (perDist_lipschitz I).continuous.comp
          ((continuous_fst.comp (continuous_apply i)).sub
            (continuous_fst.comp (continuous_apply j)))
      have hc := hcont.comp_continuousOn hZ
      obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
      refine ⟨perDist I ((Z t0 i).1 - (Z t0 j).1) - ρ, sub_pos.2 (h t0 ht0 i j hij),
        fun t ht _ => ?_⟩
      have h1 := isMinOn_iff.1 hmin t ht
      simp only [Function.comp_apply] at h1
      linarith
  choose ε hεpos hε using hpair
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ i j, x ≤ ε i j :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      Filter.mem_of_superset (Ioo_mem_nhdsGT (hεpos i j)) fun x hx => hx.2.le
  obtain ⟨x, hx, hxpos⟩ :=
    (hev.and (eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ))).exists
  have hxpos' : 0 < x := hxpos
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hxpos'
  refine ⟨k, fun t ht i j hij => ?_⟩
  have h1 := hx i j
  have h2 := hε i j t ht hij
  linarith

/-- A strictly separated continuous path on `[0,T]` stays separated on a slightly longer
interval. -/
theorem exists_extension (I : Interaction) {Z : ℝ → Config N} (hZ : Continuous Z) {ρ T : ℝ}
    (hT : 0 ≤ T) (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ρ < perDist I ((Z t i).1 - (Z t j).1)) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) (T + δ), ∀ i j, i ≠ j → ρ < perDist I ((Z t i).1 - (Z t j).1) := by
  have hev : ∀ᶠ t in 𝓝 T, ∀ i j, i ≠ j → ρ < perDist I ((Z t i).1 - (Z t j).1) :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h' => absurd hij h'
      · have hc : Continuous (fun t => perDist I ((Z t i).1 - (Z t j).1)) :=
          (perDist_lipschitz I).continuous.comp
            ((continuous_fst.comp ((continuous_apply i).comp hZ)).sub
              (continuous_fst.comp ((continuous_apply j).comp hZ)))
        exact ((hc.tendsto T).eventually
          (lt_mem_nhds (hsep T ⟨hT, le_rfl⟩ i j hij))).mono fun t ht _ => ht
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, half_pos hε, fun t ht i j hij => ?_⟩
  by_cases htT : t ≤ T
  · exact hsep t ⟨ht.1, htT⟩ i j hij
  · have htT' : T < t := not_le.1 htT
    have hd : dist t T < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.2]
    exact hball hd i j hij

/-- A regularised solution that is strictly separated on `[0,T]` is a particle solution on
`[0,T]` (the regularised force equals the particle force there, and the noise has `w(0) = 0`). -/
theorem regSol_isParticleSol (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ) {L : NNReal}
    (hF : LipschitzWith L (forceReg I N ρ)) {w : Fin N → C(ℝ≥0, Pos)} (hw0 : ∀ i, w i 0 = 0)
    (z0 : Config N) {T : ℝ≥0}
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j →
      ρ < perDist I ((regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z0 t i).1 -
        (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z0 t j).1)) :
    IsParticleSol I w z0 T (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z0) := by
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := T.2
  have hcont := regSol_continuous hF (Real.sqrt (2 * I.σ)) w z0
  have hpos : ∀ z z' : Config N, (∀ j, (z j).1 = (z' j).1) →
      forceReg I N ρ z = forceReg I N ρ z' := fun z z' h => forceReg_congr_pos I ρ h
  have h0 : ∀ i, noiseAt (w i) 0 = 0 := fun i => by simp [noiseAt, hw0]
  refine ⟨hcont.continuousOn, regSol_zero hF _ w z0, ?_, ?_, ?_, ?_⟩
  · intro t ht i j hij hmem
    have h1 := hsep t ht i j hij
    rw [perDist_eq_zero hmem] at h1
    linarith
  · intro i
    have hci : Continuous fun s => forceReg I N ρ
        (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z0 s) i :=
      (continuous_apply i).comp (hF.continuous.comp hcont)
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT0]
    exact hci.continuousOn.congr fun s hs =>
      (forceReg_eq_force I hρ (fun a b hab => hsep s hs a b hab) i).symm
  · intro i t ht
    exact regSol_position hF _ w z0 i t
  · intro i t ht
    have hint : ∫ s in (0 : ℝ)..t, forceReg I N ρ
        (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z0 s) i
        = ∫ s in (0 : ℝ)..t, force I N (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z0 s) i :=
      intervalIntegral.integral_congr fun s hs => by
        have hs' := Set.uIcc_subset_Icc ⟨le_rfl, hT0⟩ ht hs
        exact forceReg_eq_force I hρ (fun a b hab => hsep s hs' a b hab) i
    have hn : noiseInc (Real.sqrt (2 * I.σ)) w t i = Real.sqrt (2 * I.σ) • noiseAt (w i) t := by
      unfold noiseInc
      rw [h0 i, sub_zero]
    rw [regSol_velocity hF hpos (Real.sqrt (2 * I.σ)) w z0 i t, hint, hn]

/-- Below `T < lifetime` a separated regularised solution on `[0,T]` gives a solution beyond `T`,
so `T < lifetime`. -/
theorem lt_lifetime_of_sep (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ) {L : NNReal}
    (hF : LipschitzWith L (forceReg I N ρ)) {w : Fin N → C(ℝ≥0, Pos)} (hw0 : ∀ i, w i 0 = 0)
    (z0 : Config N) {T : ℝ≥0}
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j →
      ρ < perDist I ((regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z0 t i).1 -
        (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z0 t j).1)) :
    (T : ℝ≥0∞) < lifetime I w z0 := by
  obtain ⟨δ, hδ, hext⟩ := exists_extension I (regSol_continuous hF _ w z0) T.2 hsep
  obtain ⟨T', hT'⟩ : ∃ T' : ℝ≥0, (T' : ℝ) = (T : ℝ) + δ / 2 :=
    ⟨Real.toNNReal ((T : ℝ) + δ / 2), Real.coe_toNNReal _ (by linarith [NNReal.coe_nonneg T])⟩
  have hTT' : (T : ℝ) < (T' : ℝ) := by
    rw [hT']; linarith
  have hsep' : ∀ t ∈ Icc (0 : ℝ) (T' : ℝ),
      ∀ i j, i ≠ j → ρ < perDist I ((regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z0 t i).1 -
        (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z0 t j).1) := by
    intro t ht
    have h1 : t ≤ (T' : ℝ) := ht.2
    have h2 : (T' : ℝ) ≤ (T : ℝ) + δ := by rw [hT']; linarith
    exact hext t ⟨ht.1, h1.trans h2⟩
  have hpart := regSol_isParticleSol I hρ hF hw0 z0 hsep'
  have hle : (T' : ℝ≥0∞) ≤ lifetime I w z0 :=
    le_iSup₂ (f := fun (T'' : ℝ≥0) (_ : ∃ Z, IsParticleSol I w z0 T'' Z) => (T'' : ℝ≥0∞))
      T' ⟨_, hpart⟩
  calc (T : ℝ≥0∞) < (T' : ℝ≥0∞) := ENNReal.coe_lt_coe.2 (NNReal.coe_lt_coe.1 hTT')
    _ ≤ lifetime I w z0 := hle

/-- The noise increment of the regularised system is `c • noise(t)` when `w(0) = 0`. -/
theorem noiseInc_eq_of (c : ℝ) (w : Fin N → C(ℝ≥0, Pos)) (hw0 : ∀ i, w i 0 = 0) (t : ℝ)
    (i : Fin N) : noiseInc c w t i = c • noiseAt (w i) t := by
  have h0 : noiseAt (w i) 0 = 0 := by simp [noiseAt, hw0]
  unfold noiseInc
  rw [h0, sub_zero]

/-- Uniqueness on `[0,T]`: a function with the regularised shifted dynamics (derivative within
`[0,T]`) that starts at `z0` agrees with `solODE`. -/
theorem shifted_eq_solODE {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (w : Fin N → C(ℝ≥0, Pos)) (z0 : Config N) {T : ℝ}
    {Y : ℝ → Config N} (hY0 : Y 0 = z0) (hYc : ContinuousOn Y (Icc 0 T))
    (hY : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt Y (regField c F w t (Y t)) (Icc 0 T) t) :
    ∀ t ∈ Icc (0 : ℝ) T, Y t = solODE c F w z0 t := by
  have hgr := dist_le_of_trajectories_ODE (v := regField c F w) (K := 1 + L) (f := Y)
    (g := solODE c F w z0) (a := 0) (b := T) (δ := 0)
    (fun t => regField_lipschitz hF c w t) hYc
    (fun t ht => (hY t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, ht.2, fun s hs => ⟨le_trans ht.1 hs.2, hs.1.le⟩⟩))
    (solODE_continuous hF c w z0).continuousOn
    (fun t _ => ((solODE_spec hF c w z0).2 t).hasDerivWithinAt)
    (le_of_eq (by rw [hY0, (solODE_spec hF c w z0).1, dist_self]))
  intro t ht
  have h := hgr t ht
  simp only [zero_mul] at h
  exact dist_le_zero.1 h

/-- A particle solution on `[0,T]` that is strictly separated (for the parameter `ρ`) is the
regularised solution on `[0,T]`. -/
theorem solOf_eq_regSol (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ) {L : NNReal}
    (hF : LipschitzWith L (forceReg I N ρ)) {w : Fin N → C(ℝ≥0, Pos)} (hw0 : ∀ i, w i 0 = 0)
    (z0 : Config N) {T : ℝ≥0} {Z : ℝ → Config N} (hZ : IsParticleSol I w z0 T Z)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ρ < perDist I ((Z t i).1 - (Z t j).1)) :
    ∀ t ∈ Icc (0 : ℝ) T,
      Z t = regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z0 t := by
  have h0 : ∀ i, noiseAt (w i) 0 = 0 := fun i => by simp [noiseAt, hw0]
  have hYc : ContinuousOn (phaseOf I N w Z) (Icc 0 (T : ℝ)) := fun t ht =>
    (phaseOf_hasDerivWithinAt hZ ht).continuousWithinAt
  have hY0 : phaseOf I N w Z 0 = z0 := by
    funext i
    simp [phaseOf, hZ.start, h0]
  have hY : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), HasDerivWithinAt (phaseOf I N w Z)
      (regField (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w t (phaseOf I N w Z t)) (Icc 0 (T : ℝ)) t := by
    intro t ht
    refine (phaseOf_hasDerivWithinAt hZ ht).congr_deriv ?_
    funext i
    refine Prod.ext ?_ ?_
    · show (phaseOf I N w Z t i).2 + Real.sqrt (2 * I.σ) • noiseAt (w i) t
          = (phaseOf I N w Z t i).2 + noiseInc (Real.sqrt (2 * I.σ)) w t i
      rw [noiseInc_eq_of _ w hw0]
    · show force I N (phaseOf I N w Z t) i
          = forceReg I N ρ (phaseOf I N w Z t) i
      exact (forceReg_eq_force I hρ (z := phaseOf I N w Z t)
        (fun a b hab => hsep t ht a b hab) i).symm
  have hk := shifted_eq_solODE hF (Real.sqrt (2 * I.σ)) w z0 hY0 hYc hY
  intro t ht
  funext i
  have hki : phaseOf I N w Z t i = solODE (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z0 t i :=
    congrFun (hk t ht) i
  have h1a := congrArg Prod.fst hki
  have h2a := congrArg Prod.snd hki
  have h1 : (Z t i).1 = (solODE (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z0 t i).1 := h1a
  have h2' : (Z t i).2 - Real.sqrt (2 * I.σ) • noiseAt (w i) t
      = (solODE (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z0 t i).2 := h2a
  have h2 : (Z t i).2 = (solODE (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z0 t i).2 +
      noiseInc (Real.sqrt (2 * I.σ)) w t i := by
    rw [noiseInc_eq_of _ w hw0, ← h2']
    abel
  exact Prod.ext h1 h2

/-- The distance from a point outside the periods to the periods is positive. -/
theorem perDist_pos_of_not_mem (I : Interaction) {x : Pos} (hx : x ∉ I.geom.periods) :
    0 < perDist I x := by
  have h0 : 0 ≤ perDist I x := Metric.infDist_nonneg
  refine lt_of_le_of_ne h0 (fun h => hx ?_)
  have h' : Metric.infDist x I.geom.periods = 0 := h.symm
  have hcl : x ∈ closure I.geom.periods :=
    (Metric.mem_closure_iff_infDist_zero (periods_nonempty I)).2 h'
  rwa [(isClosed_periods I.geom).closure_eq] at hcl

/-- The regularisation parameter `ρ_n = 1/(n+1)`. -/
noncomputable def sepRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem sepRadius_pos (n : ℕ) : 0 < sepRadius n := by
  unfold sepRadius; positivity

theorem sepRadius_lt (k : ℕ) : sepRadius (k + 1) < 1 / ((k : ℝ) + 1) := by
  unfold sepRadius
  push_cast
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Points whose regularised solution (parameter `ρ`) has a uniform margin on `[0,T]`. -/
def SepSet (I : Interaction) (N : ℕ) (T : ℝ≥0) (ρ : ℝ) :
    Set (Config N × (Fin N → C(ℝ≥0, Pos))) :=
  ⋃ k : ℕ, ⋂ t : Icc (0 : ℝ) (T : ℝ), ⋂ i : Fin N, ⋂ j : Fin N,
    {p | i ≠ j → ρ + 1 / ((k : ℝ) + 1) ≤ perDist I
      ((regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 p.1 t.1 i).1 -
        (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 p.1 t.1 j).1)}

/-- The separation sets are measurable (countable union of closed sets). -/
theorem measurableSet_sepSet (I : Interaction) (N : ℕ) (T : ℝ≥0) {ρ : ℝ} {L : NNReal}
    (hF : LipschitzWith L (forceReg I N ρ)) : MeasurableSet (SepSet I N T ρ) := by
  refine MeasurableSet.iUnion fun k => ?_
  have hcont : ∀ t : Icc (0 : ℝ) (T : ℝ), Continuous fun p : Config N × (Fin N → C(ℝ≥0, Pos)) =>
      regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 p.1 t.1 :=
    fun t => (continuous_eval_const t).comp (regPath_continuous hF (Real.sqrt (2 * I.σ)) T.2)
  have hpt : ∀ (t : Icc (0 : ℝ) (T : ℝ)) (i j : Fin N),
      Continuous fun p : Config N × (Fin N → C(ℝ≥0, Pos)) =>
        perDist I ((regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 p.1 t.1 i).1 -
          (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 p.1 t.1 j).1) := fun t i j =>
    (perDist_lipschitz I).continuous.comp
      ((continuous_fst.comp ((continuous_apply i).comp (hcont t))).sub
        (continuous_fst.comp ((continuous_apply j).comp (hcont t))))
  have hclosed : ∀ (t : Icc (0 : ℝ) (T : ℝ)) (i j : Fin N),
      IsClosed {p : Config N × (Fin N → C(ℝ≥0, Pos)) | i ≠ j →
        ρ + 1 / ((k : ℝ) + 1) ≤ perDist I
          ((regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 p.1 t.1 i).1 -
            (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 p.1 t.1 j).1)} := by
    intro t i j
    by_cases hij : i = j
    · convert isClosed_univ using 1
      ext p
      simp [hij]
    · have hc : IsClosed {p : Config N × (Fin N → C(ℝ≥0, Pos)) |
          ρ + 1 / ((k : ℝ) + 1) ≤ perDist I
            ((regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 p.1 t.1 i).1 -
              (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 p.1 t.1 j).1)} :=
        isClosed_le continuous_const (hpt t i j)
      convert hc using 1
      ext p
      simp [hij]
  exact (isClosed_iInter fun t => isClosed_iInter fun i => isClosed_iInter fun j =>
    hclosed t i j).measurableSet

/-- The `i`-th particle path of the regularised solution on `[0,T]`, a continuous path in
phase space. -/
noncomputable def regComp (I : Interaction) {N : ℕ} (T : ℝ≥0) {ρ : ℝ} {L : NNReal}
    (hF : LipschitzWith L (forceReg I N ρ)) (w : Fin N → C(ℝ≥0, Pos)) (z0 : Config N) (i : Fin N) :
    C(Set.Icc (0 : ℝ) (T : ℝ), Phase) :=
  (⟨fun x : Config N => x i, continuous_apply i⟩ : C(Config N, Phase)).comp
    (regPath hF (Real.sqrt (2 * I.σ)) (T : ℝ) z0 w)

theorem continuous_regComp (I : Interaction) {N : ℕ} (T : ℝ≥0) {ρ : ℝ} {L : NNReal}
    (hF : LipschitzWith L (forceReg I N ρ)) (i : Fin N) :
    Continuous fun p : Config N × (Fin N → C(ℝ≥0, Pos)) => regComp I T hF p.2 p.1 i :=
  ContinuousMap.continuous_comp'.comp
    ((regPath_continuous hF (Real.sqrt (2 * I.σ)) T.2).prodMk continuous_const)

/-- On `SepSet ∩ {w(0) = 0}` the path map is the regularised path. -/
theorem pathMap_eq_regComp (I : Interaction) (N : ℕ) (T : ℝ≥0) {ρ : ℝ} {L : NNReal}
    (hρ : 0 < ρ) (hF : LipschitzWith L (forceReg I N ρ))
    (p : Config N × (Fin N → C(ℝ≥0, Pos))) (hG : ∀ i, p.2 i 0 = 0)
    (hp : p ∈ SepSet I N T ρ) :
    pathMap I T p.1 p.2 = fun i => (Sum.inl (regComp I T hF p.2 p.1 i) : CemPath T) := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hp
  have hstrict : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ i j, i ≠ j →
      ρ < perDist I ((regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 p.1 t i).1 -
        (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 p.1 t j).1) := by
    intro t ht i j hij
    have h1 := Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 hk ⟨t, ht⟩) i) j
    have h2 : ρ + 1 / ((k : ℝ) + 1) ≤ perDist I
        ((regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 p.1 t i).1 -
          (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 p.1 t j).1) := h1 hij
    have h3 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hlt := lt_lifetime_of_sep I hρ hF hG p.1 hstrict
  have hsZ := regSol_isParticleSol I hρ hF hG p.1 hstrict
  unfold pathMap
  rw [dif_pos hlt]
  funext i
  congr 1
  refine ContinuousMap.ext fun x => ?_
  exact congrFun (isParticleSol_unique I (solOf_spec I hlt) hsZ x.1 x.2) i

/-- If `T < lifetime`, the solution is strictly separated for some `ρ_n` and hence lies in
`SepSet` for that `n`. -/
theorem exists_sepSet_of_lt (I : Interaction) (N : ℕ) (T : ℝ≥0)
    (p : Config N × (Fin N → C(ℝ≥0, Pos))) (hG : ∀ i, p.2 i 0 = 0)
    (hlt : (T : ℝ≥0∞) < lifetime I p.2 p.1) : ∃ n : ℕ, p ∈ SepSet I N T (sepRadius n) := by
  have hsZ := solOf_spec I hlt
  have hcol : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ i j, i ≠ j →
      0 < perDist I ((solOf I hlt t i).1 - (solOf I hlt t j).1) := fun t ht i j hij =>
    perDist_pos_of_not_mem I (hsZ.mem_collisionFree t ht i j hij)
  obtain ⟨k0, hk0⟩ := exists_margin I (ρ := 0) T.2 hsZ.continuousOn hcol
  obtain ⟨L, hL⟩ := forceReg_lipschitz (N := N) I (sepRadius_pos (k0 + 1))
  have hsepN : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ i j, i ≠ j →
      sepRadius (k0 + 1) < perDist I ((solOf I hlt t i).1 - (solOf I hlt t j).1) := by
    intro t ht i j hij
    have h1 := hk0 t ht i j hij
    rw [zero_add] at h1
    exact lt_of_lt_of_le (sepRadius_lt k0) h1
  have heq := solOf_eq_regSol I (sepRadius_pos (k0 + 1)) hL hG p.1 hsZ hsepN
  have hstrictR : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ i j, i ≠ j →
      sepRadius (k0 + 1) < perDist I
        ((regSol (Real.sqrt (2 * I.σ)) (forceReg I N (sepRadius (k0 + 1))) p.2 p.1 t i).1 -
          (regSol (Real.sqrt (2 * I.σ)) (forceReg I N (sepRadius (k0 + 1))) p.2 p.1 t j).1) := by
    intro t ht i j hij
    rw [← heq t ht]
    exact hsepN t ht i j hij
  have hcontR : ContinuousOn (regSol (Real.sqrt (2 * I.σ)) (forceReg I N (sepRadius (k0 + 1))) p.2 p.1)
      (Icc (0 : ℝ) (T : ℝ)) :=
    (regSol_continuous hL _ p.2 p.1).continuousOn
  obtain ⟨k1, hk1⟩ := exists_margin I T.2 hcontR hstrictR
  refine ⟨k0 + 1, Set.mem_iUnion.2 ⟨k1, Set.mem_iInter.2 fun t => Set.mem_iInter.2 fun i =>
    Set.mem_iInter.2 fun j => fun hij => hk1 t.1 t.2 i j hij⟩⟩

/-- Measurability of the path map, almost everywhere for `μ ⊗ W^{⊗N}` (with `w(0) = 0`). -/
theorem pathMap_aemeasurable_of (I : Interaction) {N : ℕ} (T : ℝ≥0) (μ : Measure (Config N))
    [IsProbabilityMeasure μ] (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    AEMeasurable (fun p : Config N × (Fin N → C(ℝ≥0, Pos)) => pathMap I T p.1 p.2)
      (μ.prod (Measure.pi fun _ : Fin N => W)) := by
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  choose L hL using fun n : ℕ => forceReg_lipschitz (N := N) I (sepRadius_pos n)
  have hGm : MeasurableSet {p : Config N × (Fin N → C(ℝ≥0, Pos)) | ∀ i, p.2 i 0 = 0} := by
    have hset : {p : Config N × (Fin N → C(ℝ≥0, Pos)) | ∀ i, p.2 i 0 = 0} =
        ⋂ i : Fin N, {p | p.2 i 0 = 0} := by
      ext p; simp
    rw [hset]
    refine MeasurableSet.iInter fun i => ?_
    exact (isClosed_eq ((continuous_eval_const (0 : ℝ≥0)).comp
      ((continuous_apply i).comp continuous_snd)) continuous_const).measurableSet
  have hAm : ∀ n : ℕ, MeasurableSet (SepSet I N T (sepRadius n) ∩
      {p : Config N × (Fin N → C(ℝ≥0, Pos)) | ∀ i, p.2 i 0 = 0}) := fun n =>
    (measurableSet_sepSet I N T (hL n)).inter hGm
  have hgNm : ∀ n : ℕ, Measurable fun p : Config N × (Fin N → C(ℝ≥0, Pos)) =>
      fun i => (Sum.inl (regComp I T (hL n) p.2 p.1 i) : CemPath T) :=
    fun n => measurable_pi_iff.2 fun i =>
      measurable_inl.comp (continuous_regComp I T (hL n) i).measurable
  have hex_unique : ∀ n (p : Config N × (Fin N → C(ℝ≥0, Pos))),
      p ∈ SepSet I N T (sepRadius n) ∩ {p : Config N × (Fin N → C(ℝ≥0, Pos)) | ∀ i, p.2 i 0 = 0} →
        (fun i => (Sum.inl (regComp I T (hL n) p.2 p.1 i) : CemPath T)) =
          pathMap I T p.1 p.2 := fun n p hp =>
    (pathMap_eq_regComp I N T (sepRadius_pos n) (hL n) p hp.2 hp.1).symm
  classical
  let g : Config N × (Fin N → C(ℝ≥0, Pos)) → (Fin N → CemPath T) := fun p =>
    if h : ∃ n, p ∈ SepSet I N T (sepRadius n) ∩
        {p : Config N × (Fin N → C(ℝ≥0, Pos)) | ∀ i, p.2 i 0 = 0} then
      (fun i => (Sum.inl (regComp I T (hL (Classical.choose h)) p.2 p.1 i) : CemPath T))
    else fun _ => Sum.inr ()
  have hgA : ∀ n (p : Config N × (Fin N → C(ℝ≥0, Pos))),
      p ∈ SepSet I N T (sepRadius n) ∩ {p : Config N × (Fin N → C(ℝ≥0, Pos)) | ∀ i, p.2 i 0 = 0} →
        g p = fun i => (Sum.inl (regComp I T (hL n) p.2 p.1 i) : CemPath T) := by
    intro n p hp
    have hex : ∃ m, p ∈ SepSet I N T (sepRadius m) ∩
        {p : Config N × (Fin N → C(ℝ≥0, Pos)) | ∀ i, p.2 i 0 = 0} := ⟨n, hp⟩
    show (if h : ∃ m, p ∈ SepSet I N T (sepRadius m) ∩
        {p : Config N × (Fin N → C(ℝ≥0, Pos)) | ∀ i, p.2 i 0 = 0} then
          (fun i => (Sum.inl (regComp I T (hL (Classical.choose h)) p.2 p.1 i) : CemPath T))
        else fun _ => Sum.inr ()) = _
    rw [dif_pos hex]
    have h1 := hex_unique (Classical.choose hex) p (Classical.choose_spec hex)
    have h2 := hex_unique n p hp
    rw [h1, ← h2]
  have hgnone : ∀ p : Config N × (Fin N → C(ℝ≥0, Pos)),
      ¬ (∃ n, p ∈ SepSet I N T (sepRadius n) ∩
        {p : Config N × (Fin N → C(ℝ≥0, Pos)) | ∀ i, p.2 i 0 = 0}) →
        g p = fun _ => Sum.inr () := by
    intro p hex
    show (if h : ∃ m, p ∈ SepSet I N T (sepRadius m) ∩
        {p : Config N × (Fin N → C(ℝ≥0, Pos)) | ∀ i, p.2 i 0 = 0} then
          (fun i => (Sum.inl (regComp I T (hL (Classical.choose h)) p.2 p.1 i) : CemPath T))
        else fun _ => Sum.inr ()) = _
    rw [dif_neg hex]
  have hgm : Measurable g := by
    intro B hB
    have hset : g ⁻¹' B =
        (⋃ n, (SepSet I N T (sepRadius n) ∩
          {p : Config N × (Fin N → C(ℝ≥0, Pos)) | ∀ i, p.2 i 0 = 0}) ∩
          ((fun p : Config N × (Fin N → C(ℝ≥0, Pos)) =>
            fun i => (Sum.inl (regComp I T (hL n) p.2 p.1 i) : CemPath T)) ⁻¹' B)) ∪
        ((⋃ n, (SepSet I N T (sepRadius n) ∩
          {p : Config N × (Fin N → C(ℝ≥0, Pos)) | ∀ i, p.2 i 0 = 0})))ᶜ ∩
          {_p : Config N × (Fin N → C(ℝ≥0, Pos)) | (fun _ : Fin N => (Sum.inr () : CemPath T)) ∈ B} := by
      ext p
      constructor
      · intro hpB
        have hpB' : g p ∈ B := hpB
        by_cases hp : ∃ n, p ∈ SepSet I N T (sepRadius n) ∩
            {p : Config N × (Fin N → C(ℝ≥0, Pos)) | ∀ i, p.2 i 0 = 0}
        · obtain ⟨n, hn⟩ := hp
          have hgn := hgA n p hn
          refine Set.mem_union_left _ (Set.mem_iUnion.2 ⟨n, hn, ?_⟩)
          show (fun i => (Sum.inl (regComp I T (hL n) p.2 p.1 i) : CemPath T)) ∈ B
          rw [← hgn]
          exact hpB'
        · refine Set.mem_union_right _ ⟨fun h => hp (Set.mem_iUnion.1 h), ?_⟩
          show (fun _ : Fin N => (Sum.inr () : CemPath T)) ∈ B
          rw [← hgnone p hp]
          exact hpB'
      · intro hpB
        rcases hpB with hpB | hpB
        · obtain ⟨n, hmem⟩ := Set.mem_iUnion.1 hpB
          show g p ∈ B
          rw [hgA n p hmem.1]
          exact hmem.2
        · have hnot : ¬ (∃ n, p ∈ SepSet I N T (sepRadius n) ∩
              {p : Config N × (Fin N → C(ℝ≥0, Pos)) | ∀ i, p.2 i 0 = 0}) :=
            fun h => hpB.1 (Set.mem_iUnion.2 h)
          show g p ∈ B
          rw [hgnone p hnot]
          exact hpB.2
    rw [hset]
    exact (MeasurableSet.iUnion fun n => (hAm n).inter (hgNm n hB)).union
      (((MeasurableSet.iUnion fun n => hAm n).compl).inter (MeasurableSet.const _))
  have hGae : ∀ᵐ p ∂(μ.prod (Measure.pi fun _ : Fin N => W)),
      p ∈ {p : Config N × (Fin N → C(ℝ≥0, Pos)) | ∀ i, p.2 i 0 = 0} := by
    have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => W), ∀ i, x i 0 = 0 :=
      ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => W) i).ae
        (wiener_ae_zero hW)
    exact (Measure.quasiMeasurePreserving_snd).ae h1
  refine ⟨g, hgm, ?_⟩
  filter_upwards [hGae] with p hp
  by_cases hex : ∃ n, p ∈ SepSet I N T (sepRadius n) ∩
      {p : Config N × (Fin N → C(ℝ≥0, Pos)) | ∀ i, p.2 i 0 = 0}
  · obtain ⟨n, hn⟩ := hex
    rw [hgA n p hn]
    exact (hex_unique n p hn).symm
  · rw [hgnone p hex]
    by_cases hlt : (T : ℝ≥0∞) < lifetime I p.2 p.1
    · obtain ⟨n, hn⟩ := exists_sepSet_of_lt I N T p hp hlt
      exact absurd ⟨n, hn, hp⟩ hex
    · exact pathMap_of_le I (not_lt.1 hlt)

end VPFPChaos
