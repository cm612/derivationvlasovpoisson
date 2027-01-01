module

public import VPFPChaos.Tracking.F1.EnergyZero

/-!
# Block F1: deterministic existence at `ν = 0` for the `1/N`-scaled subsystem

Using conservation of `trkF1_energyReal` (`EnergyZero.lean`), every collision-free
`ν = 0` solution on `n` particles with scale `N` stays in a compact subset of the
collision-free configuration space on finite time intervals.  The Part C escape theorem
`particle_lifetime_exit` then yields `lifetime = ⊤`, and a global solution follows.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- At `ν = 0`, the solution does not depend on the noise path. -/
theorem trkF1_isSolN_zero_noise_irrel {N n : ℕ} {T : ℝ} {z0 : Config n}
    {w w' : Noise n} {Z : ℝ → Config n}
    (h : trkF1_IsSolN N 0 T z0 w Z) : trkF1_IsSolN N 0 T z0 w' Z := by
  refine ⟨h.continuousOn, h.noCollision, h.position, fun t ht i => ?_⟩
  have hv := h.velocity t ht i
  simpa using hv

/-- A zero-noise particle solution of the scaled interaction at `σ = 1` is a `ν = 0`
solution of `trkF1_IsSolN`. -/
theorem trkF1_isSolN_zero_of_isParticleSol_zeroNoise {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    {T : ℝ≥0} {z0 : Config n} {Z : ℝ → Config n}
    (h : IsParticleSol (trkF1_scaledI N n hN hn 1 one_pos)
      (trkS1_zeroNoise n) z0 T Z) :
    trkF1_IsSolN N 0 (T : ℝ) z0 (trkS1_zeroNoise n) Z := by
  let I := trkF1_scaledI N n hN hn 1 one_pos
  refine ⟨h.continuousOn, ?_, fun t ht i => h.position i t ht, ?_⟩
  · intro t ht i j hij
    have hmem := h.mem_collisionFree t ht i j hij
    rw [show I.geom = Geometry.whole from rfl] at hmem
    simpa only [Geometry.periods, mem_singleton_iff, sub_eq_zero] using hmem
  · intro t ht i
    have hv := h.velocity i t ht
    have hforce : (fun s => force I n (Z s) i) = fun s => trkF1_forceN N (Z s) i := by
      funext s
      exact trkF1_scaledI_force N n hN hn 1 one_pos (Z s) i
    rw [hforce] at hv
    simpa [I, trkF1_scaledI, wholeInteraction, trkS1_zeroNoise,
      noiseAt] using hv

/-- Energy bounds for a `ν = 0` scaled solution on `[0,T]` with `T ≤ S`. -/
theorem trkF1_isSolN_zero_bounds {N n : ℕ} (hN : 0 < N) (hn : 0 < n) {T S : ℝ}
    {z0 : Config n} {w : Noise n} {Z : ℝ → Config n} (hT : 0 ≤ T) (hTS : T ≤ S)
    (_hS0 : 0 ≤ S) (hZ : trkF1_IsSolN N 0 T z0 w Z) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    let E0 := trkF1_energyReal N z0
    let Bv := Real.sqrt ((N : ℝ) * E0)
    ‖Z t‖ ≤ max (‖z0‖ + S * Bv) Bv ∧
      ∀ i j : Fin n, i ≠ j →
        (E0 * (N : ℝ) ^ 2 / 2 + 1)⁻¹ ≤ ‖(Z t i).1 - (Z t j).1‖ := by
  intro E0 Bv
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hE0 : 0 ≤ E0 := trkF1_energyReal_nonneg N z0
  have hZ0 : Z 0 = z0 := by
    funext i
    have hp := hZ.position 0 ⟨le_rfl, hT⟩ i
    have hv := hZ.velocity 0 ⟨le_rfl, hT⟩ i
    simp only [intervalIntegral.integral_same, add_zero] at hp hv
    simp only [mul_zero, Real.sqrt_zero, zero_smul, add_zero] at hv
    exact Prod.ext hp hv
  have hEt : trkF1_energyReal N (Z t) = E0 := by
    rw [trkF1_nuZeroEnergy hN hn hT hZ t ht, hZ0]
  have hpair_nonneg : ∀ a : Fin n, 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => a < j),
      ‖(Z t a).1 - (Z t j).1‖⁻¹ := fun a =>
    Finset.sum_nonneg fun j _ => inv_nonneg.mpr (norm_nonneg _)
  have hkin_nonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin n, ‖(Z t i).2‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hNr.le) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  -- velocity bound at every time
  have hvel (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) (i : Fin n) :
      ‖(Z u i).2‖ ≤ Bv := by
    have hEu : trkF1_energyReal N (Z u) = E0 := by
      rw [trkF1_nuZeroEnergy hN hn hT hZ u hu, hZ0]
    have hkin_le : (N : ℝ)⁻¹ * ∑ j : Fin n, ‖(Z u j).2‖ ^ 2 ≤ E0 := by
      rw [← hEu]
      unfold trkF1_energyReal
      exact le_add_of_nonneg_right (mul_nonneg
        (by have : 0 ≤ ((N : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _); positivity)
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ =>
          inv_nonneg.mpr (norm_nonneg _)))
    have hsum_le : ∑ j : Fin n, ‖(Z u j).2‖ ^ 2 ≤ (N : ℝ) * E0 := by
      have hdiv : (∑ j : Fin n, ‖(Z u j).2‖ ^ 2) / (N : ℝ) ≤ E0 := by
        simpa [div_eq_inv_mul] using hkin_le
      rw [div_le_iff₀ hNr] at hdiv
      simpa [mul_comm] using hdiv
    have hle_sum : ‖(Z u i).2‖ ^ 2 ≤ ∑ j : Fin n, ‖(Z u j).2‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (‖(Z u j).2‖)) (Finset.mem_univ i)
    have hsq : ‖(Z u i).2‖ ^ 2 ≤ (N : ℝ) * E0 := hle_sum.trans hsum_le
    exact Real.le_sqrt_of_sq_le hsq
  have hBv_nonneg : 0 ≤ Bv := Real.sqrt_nonneg _
  -- position bound
  have hpos_bound (i : Fin n) : ‖(Z t i).1‖ ≤ ‖z0‖ + S * Bv := by
    have hpos_eq := hZ.position t ht i
    have hInt : ‖∫ u in (0 : ℝ)..t, (Z u i).2‖ ≤ Bv * S := by
      have hraw := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
        (C := Bv) (f := fun u => (Z u i).2) (by
          intro u hu
          rw [Set.uIoc_of_le ht.1] at hu
          exact hvel u ⟨hu.1.le, hu.2.trans ht.2⟩ i)
      have htS : t ≤ S := ht.2.trans hTS
      calc
        ‖∫ u in (0 : ℝ)..t, (Z u i).2‖ ≤ Bv * |t - (0 : ℝ)| := hraw
        _ = Bv * t := by rw [sub_zero, abs_of_nonneg ht.1]
        _ ≤ Bv * S := mul_le_mul_of_nonneg_left htS hBv_nonneg
    calc
      ‖(Z t i).1‖ = ‖(z0 i).1 + ∫ u in (0 : ℝ)..t, (Z u i).2‖ := by rw [hpos_eq]
      _ ≤ ‖(z0 i).1‖ + ‖∫ u in (0 : ℝ)..t, (Z u i).2‖ := norm_add_le _ _
      _ ≤ ‖z0‖ + Bv * S := by
        have hz0i : ‖(z0 i).1‖ ≤ ‖z0‖ := (norm_fst_le _).trans (norm_le_pi_norm z0 i)
        nlinarith
      _ = ‖z0‖ + S * Bv := by ring
  have hM_nonneg : 0 ≤ max (‖z0‖ + S * Bv) Bv :=
    le_trans hBv_nonneg (le_max_right _ _)
  constructor
  · refine (pi_norm_le_iff_of_nonneg hM_nonneg).mpr fun i => ?_
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · exact (hpos_bound i).trans (le_max_left _ _)
    · exact (hvel t ht i).trans (le_max_right _ _)
  · -- separation lower bound
    intro i j hij
    have hsep_pair (a b : Fin n) (hab : a < b) :
        (E0 * (N : ℝ) ^ 2 / 2 + 1)⁻¹ ≤ ‖(Z t a).1 - (Z t b).1‖ := by
      have hne : (Z t a).1 - (Z t b).1 ≠ 0 :=
        sub_ne_zero.mpr (hZ.noCollision t ht a b hab.ne)
      have hpos : 0 < ‖(Z t a).1 - (Z t b).1‖ := norm_pos_iff.mpr hne
      have hb0 : 0 ≤ E0 * (N : ℝ) ^ 2 / 2 := by positivity
      have hb1 : 0 < E0 * (N : ℝ) ^ 2 / 2 + 1 := by linarith
      have hsum_nonneg : 0 ≤ ∑ a : Fin n,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => a < j),
            ‖(Z t a).1 - (Z t j).1‖⁻¹ :=
        Finset.sum_nonneg fun a _ => hpair_nonneg a
      have hinv_le_sum : ‖(Z t a).1 - (Z t b).1‖⁻¹ ≤
          ∑ a : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => a < j),
            ‖(Z t a).1 - (Z t j).1‖⁻¹ := by
        have hinner : ‖(Z t a).1 - (Z t b).1‖⁻¹ ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => a < j),
              ‖(Z t a).1 - (Z t j).1‖⁻¹ :=
          Finset.single_le_sum (f := fun j => ‖(Z t a).1 - (Z t j).1‖⁻¹)
            (fun j _ => inv_nonneg.mpr (norm_nonneg _))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩)
        exact hinner.trans (Finset.single_le_sum
          (f := fun a : Fin n => ∑ j ∈ Finset.univ.filter (fun j : Fin n => a < j),
            ‖(Z t a).1 - (Z t j).1‖⁻¹)
          (fun a _ => hpair_nonneg a) (Finset.mem_univ a))
      have hcoef_nonneg : 0 ≤ 2 * ((N : ℝ) ^ 2)⁻¹ := by
        have : 0 ≤ ((N : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
        positivity
      have hpair_le : 2 * ((N : ℝ) ^ 2)⁻¹ *
          ∑ a : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => a < j),
            ‖(Z t a).1 - (Z t j).1‖⁻¹ ≤ E0 := by
        rw [← hEt]
        unfold trkF1_energyReal
        exact le_add_of_nonneg_left hkin_nonneg
      have hcoef_le : 2 * ((N : ℝ) ^ 2)⁻¹ * ‖(Z t a).1 - (Z t b).1‖⁻¹ ≤ E0 :=
        (mul_le_mul_of_nonneg_left hinv_le_sum hcoef_nonneg).trans hpair_le
      have hcoef_pos : 0 < 2 * ((N : ℝ) ^ 2)⁻¹ := by
        have hNsq : 0 < (N : ℝ) ^ 2 := by positivity
        positivity
      have hinv_le : ‖(Z t a).1 - (Z t b).1‖⁻¹ ≤ E0 * (N : ℝ) ^ 2 / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hcoef_le
          (show 0 ≤ (N : ℝ) ^ 2 / 2 by positivity)
        have hL : (2 * ((N : ℝ) ^ 2)⁻¹ * ‖(Z t a).1 - (Z t b).1‖⁻¹) *
            ((N : ℝ) ^ 2 / 2) = ‖(Z t a).1 - (Z t b).1‖⁻¹ := by
          field_simp [hNr.ne']
        have hR : E0 * ((N : ℝ) ^ 2 / 2) = E0 * (N : ℝ) ^ 2 / 2 := by ring
        rw [hL, hR] at hmul
        exact hmul
      have hmul : 1 ≤ ‖(Z t a).1 - (Z t b).1‖ * (E0 * (N : ℝ) ^ 2 / 2) := by
        have h := mul_le_mul_of_nonneg_right hinv_le (le_of_lt hpos)
        rw [inv_mul_cancel₀ hpos.ne'] at h
        simpa [mul_comm] using h
      have hbig : 1 ≤ ‖(Z t a).1 - (Z t b).1‖ * (E0 * (N : ℝ) ^ 2 / 2 + 1) := by
        nlinarith [hpos]
      have hstep : (E0 * (N : ℝ) ^ 2 / 2 + 1)⁻¹ *
          (E0 * (N : ℝ) ^ 2 / 2 + 1) ≤
            ‖(Z t a).1 - (Z t b).1‖ * (E0 * (N : ℝ) ^ 2 / 2 + 1) := by
        rw [inv_mul_cancel₀ hb1.ne']
        nlinarith
      exact (mul_le_mul_iff_left₀ hb1).mp hstep
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hsep_pair i j hlt
    · rw [show (Z t i).1 - (Z t j).1 = -((Z t j).1 - (Z t i).1) by abel, norm_neg]
      exact hsep_pair j i hgt

/-- **Block F1, `ν = 0` existence for the `1/N`-scaled subsystem.** Every collision-free
initial configuration of `n ≥ 1` particles admits a global solution of `trkF1_IsSolN N 0`
on `[0,T]` for any `T ≥ 0`. -/
theorem trkF1_nuZeroSolN {N n : ℕ} (hN : 0 < N) (hn : 0 < n) {T : ℝ} (hT : 0 ≤ T)
    {z0 : Config n} (hz0 : z0 ∈ collisionFree Geometry.whole n) :
    ∃ Z : ℝ → Config n,
      trkF1_IsSolN N 0 T z0 (trkS1_zeroNoise n) Z := by
  classical
  let I0 := trkF1_scaledI N n hN hn 1 one_pos
  let w0 : Noise n := trkS1_zeroNoise n
  have hw0 : ∀ i, w0 i 0 = 0 := by
    intro i
    simp [w0, trkS1_zeroNoise]
  have hz0' : z0 ∈ collisionFree I0.geom n := by
    simpa [I0, trkF1_scaledI, wholeInteraction] using hz0
  have hlife : lifetime I0 w0 z0 = ⊤ := by
    by_contra hfin
    have hpos : (0 : ℝ≥0∞) < lifetime I0 w0 z0 := by
      have := particle_lifetime_pos I0 z0 hz0' w0 hw0
      simpa using this
    let ξ := lifetime I0 w0 z0
    let ξr : ℝ := ξ.toReal
    let S : ℝ := ξr + 1
    have hS0 : 0 ≤ S := by
      have : 0 ≤ ξr := ENNReal.toReal_nonneg
      linarith
    let E0 := trkF1_energyReal N z0
    let Bv := Real.sqrt ((N : ℝ) * E0)
    let M := max (‖z0‖ + S * Bv) Bv
    let r : ℝ := (E0 * (N : ℝ) ^ 2 / 2 + 1)⁻¹
    have hr_pos : 0 < r := by
      have hE0 := trkF1_energyReal_nonneg N z0
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have : 0 < E0 * (N : ℝ) ^ 2 / 2 + 1 := by positivity
      exact inv_pos.mpr this
    let K : Set (Config n) :=
      {z | ‖z‖ ≤ M ∧ ∀ i j : Fin n, i ≠ j → r ≤ ‖(z i).1 - (z j).1‖}
    have hKO : K ⊆ collisionFree I0.geom n := by
      intro z hz i j hij
      rw [show I0.geom = Geometry.whole from rfl]
      have hsep := hz.2 i j hij
      have hposnorm : 0 < ‖(z i).1 - (z j).1‖ := lt_of_lt_of_le hr_pos hsep
      have hne0 : (z i).1 - (z j).1 ≠ 0 := by
        intro h0
        have : ‖(z i).1 - (z j).1‖ = 0 := by simp [h0]
        linarith
      intro hmem
      exact hne0 (by simpa [Geometry.periods] using hmem)
    have hKclosed : IsClosed K := by
      have h1 : IsClosed {z : Config n | ‖z‖ ≤ M} :=
        isClosed_le continuous_norm continuous_const
      have h2 : IsClosed {z : Config n | ∀ i j : Fin n, i ≠ j →
          r ≤ ‖(z i).1 - (z j).1‖} := by
        have hset : {z : Config n | ∀ i j : Fin n, i ≠ j →
            r ≤ ‖(z i).1 - (z j).1‖} =
          ⋂ i : Fin n, ⋂ j : Fin n,
            {z : Config n | i = j ∨ r ≤ ‖(z i).1 - (z j).1‖} := by
          ext z
          simp only [Set.mem_ofPred_eq, mem_iInter]
          constructor
          · intro h i j
            by_cases hij : i = j
            · exact Or.inl hij
            · exact Or.inr (h i j hij)
          · intro h i j hij
            rcases h i j with heq | hle
            · exact absurd heq hij
            · exact hle
        rw [hset]
        refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
        by_cases hij : i = j
        · simp [hij]
        · have hcont : Continuous fun z : Config n => ‖(z i).1 - (z j).1‖ := by
            fun_prop
          simpa [hij] using isClosed_le continuous_const hcont
      have hset : K = {z : Config n | ‖z‖ ≤ M} ∩
          {z : Config n | ∀ i j : Fin n, i ≠ j → r ≤ ‖(z i).1 - (z j).1‖} := rfl
      rw [hset]
      exact h1.inter h2
    have hKcompact : IsCompact K := by
      refine (isCompact_closedBall (0 : Config n) M).of_isClosed_subset hKclosed ?_
      intro z hz
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
    obtain ⟨T', hT'ge, hT'lt, hexit⟩ :=
      particle_lifetime_exit I0 z0 w0 hw0 hfin hKcompact hKO 0 hpos
    obtain ⟨Zsol, hZsol⟩ := exists_solution_of_lt_lifetime hT'lt
    have hZsol_sol : trkF1_IsSolN N 0 (T' : ℝ) z0 w0 Zsol :=
      trkF1_isSolN_zero_of_isParticleSol_zeroNoise hN hn hZsol
    have hT'le : (T' : ℝ) ≤ S := by
      have hlt : (T' : ℝ) < ξ.toReal := by
        have := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hfin).2 hT'lt
        rwa [ENNReal.coe_toReal] at this
      dsimp [S, ξr]
      linarith
    have hstay : ∀ t ∈ Icc (0 : ℝ) T', Zsol t ∈ K := by
      intro t ht
      have hb := trkF1_isSolN_zero_bounds hN hn T'.2 hT'le hS0 hZsol_sol t ht
      exact hb
    obtain ⟨t, htmem, hnotK⟩ := hexit Zsol hZsol
    exact hnotK (hstay t htmem)
  let Tn : ℝ≥0 := ⟨T, hT⟩
  have hTlt : (Tn : ℝ≥0∞) < lifetime I0 w0 z0 := by
    rw [hlife]
    exact ENNReal.coe_lt_top
  obtain ⟨Z, hZ⟩ := exists_solution_of_lt_lifetime hTlt
  have hIs := trkF1_isSolN_zero_of_isParticleSol_zeroNoise hN hn hZ
  have hTn : (Tn : ℝ) = T := NNReal.coe_mk T hT
  exact ⟨Z, by simpa [hTn] using hIs⟩

end VPFPChaos.Tracking.F1
