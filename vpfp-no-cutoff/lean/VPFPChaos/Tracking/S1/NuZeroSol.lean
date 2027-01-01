module

public import VPFPChaos.Tracking.S1.Energy

/-!
# Block S1: global deterministic existence at `ν = 0`

Using energy conservation (`Energy.lean`), every collision-free `ν = 0` trajectory stays in a
compact subset of the collision-free configurations on any finite time interval.  The Part C
escape theorem `particle_lifetime_exit` then shows that the lifetime of the deterministic
system is `⊤`, and `exists_solution_of_lt_lifetime` yields `trkS1_nuZeroSol`.

The bounds are the elementary ones from the energy:
`|V_i|² ≤ N ℰ₀`, `|X_i(t)| ≤ |X_i(0)| + t √(N ℰ₀)` and
`|X_i - X_j| ≥ (ℰ₀ N² / 2 + 1)⁻¹`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- A `ν = 0` solution starts at `z0`. -/
theorem isSol_zero_start {N : ℕ} {T : ℝ} {z0 : Config N} {w : Noise N} {Z : ℝ → Config N}
    (hT : 0 ≤ T) (hZ : IsSol 0 T z0 w Z) : Z 0 = z0 := by
  funext i
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hp := hZ.position 0 h0 i
  have hv := hZ.velocity 0 h0 i
  simp only [intervalIntegral.integral_same, add_zero] at hp hv
  simp only [mul_zero, Real.sqrt_zero, zero_smul, add_zero] at hv
  exact Prod.ext hp hv

/-- The tracking energy is nonnegative. -/
theorem trkS1_energy_nonneg (N : ℕ) (z : Config N) : 0 ≤ trkS1_energy N z := by
  unfold trkS1_energy
  refine add_nonneg ?_ ?_
  · refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) ?_
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · refine mul_nonneg ?_ ?_
    · have : 0 ≤ ((N : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
      positivity
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        inv_nonneg.mpr (norm_nonneg _)

/-- A zero-noise particle solution of a positive-`σ` whole-space interaction is a `ν = 0`
tracking solution, because the noise term vanishes at the zero path. -/
theorem isSol_zero_of_isParticleSol_zeroNoise {N : ℕ} {T : ℝ≥0} {z0 : Config N}
    {Z : ℝ → Config N}
    (h : IsParticleSol (wholeI 1 one_pos) (trkS1_zeroNoise N) z0 T Z) :
    IsSol 0 (T : ℝ) z0 (trkS1_zeroNoise N) Z := by
  have hforce : ∀ (z : Config N) (i : Fin N),
      force (wholeI 1 one_pos) N z i = forceC N z i :=
    fun z i => (forceC_eq_wholeI 1 one_pos N z i).symm
  refine ⟨h.continuousOn, ?_, fun t ht i => h.position i t ht, ?_⟩
  · intro t ht i j hij
    have hmem := h.mem_collisionFree t ht i j hij
    rw [show (wholeI 1 one_pos).geom = Geometry.whole from rfl] at hmem
    simpa only [Geometry.periods, mem_singleton_iff, sub_eq_zero] using hmem
  · intro t ht i
    have hv := h.velocity i t ht
    simp only [hforce] at hv
    simpa [trkS1_zeroNoise, noiseAt, wholeI, wholeInteraction] using hv

/-- Energy bounds for a `ν = 0` solution on `[0,T]` with `T ≤ S`. -/
theorem isSol_zero_bounds {N : ℕ} [NeZero N] {T S : ℝ} {z0 : Config N} {w : Noise N}
    {Z : ℝ → Config N} (hT : 0 ≤ T) (hTS : T ≤ S) (_hS0 : 0 ≤ S)
    (hZ : IsSol 0 T z0 w Z) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    let E0 := trkS1_energy N z0
    let Bv := Real.sqrt ((N : ℝ) * E0)
    ‖Z t‖ ≤ max (‖z0‖ + S * Bv) Bv ∧
      ∀ i j : Fin N, i ≠ j →
        (E0 * (N : ℝ) ^ 2 / 2 + 1)⁻¹ ≤ ‖(Z t i).1 - (Z t j).1‖ := by
  intro E0 Bv
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hE0 : 0 ≤ E0 := trkS1_energy_nonneg N z0
  have hZ0 : Z 0 = z0 := isSol_zero_start hT hZ
  have hEt : trkS1_energy N (Z t) = E0 := by
    rw [nuZeroEnergy_proof N hN1 T hT z0 w Z hZ t ht, hZ0]
  have hpair_nonneg : ∀ a : Fin N, 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => a < j),
      ‖(Z t a).1 - (Z t j).1‖⁻¹ := fun a =>
    Finset.sum_nonneg fun j _ => inv_nonneg.mpr (norm_nonneg _)
  have hkin_nonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(Z t i).2‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  -- velocity bound at every time
  have hvel (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) (i : Fin N) :
      ‖(Z u i).2‖ ≤ Bv := by
    have hEu : trkS1_energy N (Z u) = E0 := by
      rw [nuZeroEnergy_proof N hN1 T hT z0 w Z hZ u hu, hZ0]
    have hkin_le : (N : ℝ)⁻¹ * ∑ j : Fin N, ‖(Z u j).2‖ ^ 2 ≤ E0 := by
      rw [← hEu]
      unfold trkS1_energy
      exact le_add_of_nonneg_right (mul_nonneg
        (by have : 0 ≤ ((N : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _); positivity)
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ =>
          inv_nonneg.mpr (norm_nonneg _)))
    have hsum_le : ∑ j : Fin N, ‖(Z u j).2‖ ^ 2 ≤ (N : ℝ) * E0 := by
      have hdiv : (∑ j : Fin N, ‖(Z u j).2‖ ^ 2) / (N : ℝ) ≤ E0 := by
        simpa [div_eq_inv_mul] using hkin_le
      rw [div_le_iff₀ hNpos] at hdiv
      simpa [mul_comm] using hdiv
    have hle_sum : ‖(Z u i).2‖ ^ 2 ≤ ∑ j : Fin N, ‖(Z u j).2‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (‖(Z u j).2‖)) (Finset.mem_univ i)
    have hsq : ‖(Z u i).2‖ ^ 2 ≤ (N : ℝ) * E0 := hle_sum.trans hsum_le
    exact Real.le_sqrt_of_sq_le hsq
  have hBv_nonneg : 0 ≤ Bv := Real.sqrt_nonneg _
  -- position bound
  have hpos_bound (i : Fin N) : ‖(Z t i).1‖ ≤ ‖z0‖ + S * Bv := by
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
    have hsep_pair (a b : Fin N) (hab : a < b) :
        (E0 * (N : ℝ) ^ 2 / 2 + 1)⁻¹ ≤ ‖(Z t a).1 - (Z t b).1‖ := by
      have hne : (Z t a).1 - (Z t b).1 ≠ 0 :=
        sub_ne_zero.mpr (hZ.noCollision t ht a b hab.ne)
      have hpos : 0 < ‖(Z t a).1 - (Z t b).1‖ := norm_pos_iff.mpr hne
      have hb0 : 0 ≤ E0 * (N : ℝ) ^ 2 / 2 := by positivity
      have hb1 : 0 < E0 * (N : ℝ) ^ 2 / 2 + 1 := by linarith
      have hsum_nonneg : 0 ≤ ∑ a : Fin N,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => a < j),
            ‖(Z t a).1 - (Z t j).1‖⁻¹ :=
        Finset.sum_nonneg fun a _ => hpair_nonneg a
      have hinv_le_sum : ‖(Z t a).1 - (Z t b).1‖⁻¹ ≤
          ∑ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => a < j),
            ‖(Z t a).1 - (Z t j).1‖⁻¹ := by
        have hinner : ‖(Z t a).1 - (Z t b).1‖⁻¹ ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin N => a < j),
              ‖(Z t a).1 - (Z t j).1‖⁻¹ :=
          Finset.single_le_sum (f := fun j => ‖(Z t a).1 - (Z t j).1‖⁻¹)
            (fun j _ => inv_nonneg.mpr (norm_nonneg _))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩)
        exact hinner.trans (Finset.single_le_sum
          (f := fun a : Fin N => ∑ j ∈ Finset.univ.filter (fun j : Fin N => a < j),
            ‖(Z t a).1 - (Z t j).1‖⁻¹)
          (fun a _ => hpair_nonneg a) (Finset.mem_univ a))
      have hcoef_nonneg : 0 ≤ 2 * ((N : ℝ) ^ 2)⁻¹ := by
        have : 0 ≤ ((N : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
        positivity
      have hpair_le : 2 * ((N : ℝ) ^ 2)⁻¹ *
          ∑ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => a < j),
            ‖(Z t a).1 - (Z t j).1‖⁻¹ ≤ E0 := by
        rw [← hEt]
        unfold trkS1_energy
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
          field_simp [hNpos.ne']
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

/-- **Block S1 global existence at `ν = 0`.** -/
theorem nuZeroSol_proof : trkS1_nuZeroSol := by
  intro N hN T hT z0 hz0
  classical
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
  let I0 : Interaction := wholeI 1 one_pos
  let w0 : Noise N := trkS1_zeroNoise N
  have hw0 : ∀ i, w0 i 0 = 0 := by
    intro i
    simp [w0, trkS1_zeroNoise]
  have hz0' : z0 ∈ collisionFree I0.geom N := by
    simpa [I0, wholeI, wholeInteraction] using hz0
  -- prove lifetime is top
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
    let E0 := trkS1_energy N z0
    let Bv := Real.sqrt ((N : ℝ) * E0)
    let M := max (‖z0‖ + S * Bv) Bv
    let r : ℝ := (E0 * (N : ℝ) ^ 2 / 2 + 1)⁻¹
    have hr_pos : 0 < r := by
      have hE0 := trkS1_energy_nonneg N z0
      have : 0 < E0 * (N : ℝ) ^ 2 / 2 + 1 := by positivity
      exact inv_pos.mpr this
    let K : Set (Config N) :=
      {z | ‖z‖ ≤ M ∧ ∀ i j : Fin N, i ≠ j → r ≤ ‖(z i).1 - (z j).1‖}
    have hKO : K ⊆ collisionFree I0.geom N := by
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
      have h1 : IsClosed {z : Config N | ‖z‖ ≤ M} :=
        isClosed_le continuous_norm continuous_const
      have h2 : IsClosed {z : Config N | ∀ i j : Fin N, i ≠ j →
          r ≤ ‖(z i).1 - (z j).1‖} := by
        have hset : {z : Config N | ∀ i j : Fin N, i ≠ j →
            r ≤ ‖(z i).1 - (z j).1‖} =
          ⋂ i : Fin N, ⋂ j : Fin N,
            {z : Config N | i = j ∨ r ≤ ‖(z i).1 - (z j).1‖} := by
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
        · have hcont : Continuous fun z : Config N => ‖(z i).1 - (z j).1‖ := by
            fun_prop
          simpa [hij] using isClosed_le continuous_const hcont
      have hset : K = {z : Config N | ‖z‖ ≤ M} ∩
          {z : Config N | ∀ i j : Fin N, i ≠ j → r ≤ ‖(z i).1 - (z j).1‖} := rfl
      rw [hset]
      exact h1.inter h2
    have hKcompact : IsCompact K := by
      refine (isCompact_closedBall (0 : Config N) M).of_isClosed_subset hKclosed ?_
      intro z hz
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
    obtain ⟨T', hT'ge, hT'lt, hexit⟩ :=
      particle_lifetime_exit I0 z0 w0 hw0 hfin hKcompact hKO 0 hpos
    obtain ⟨Zsol, hZsol⟩ := exists_solution_of_lt_lifetime hT'lt
    have hZsol_sol : IsSol 0 (T' : ℝ) z0 w0 Zsol := by
      have hP := hZsol
      -- convert the particle solution of `I0` with zero noise to a `ν = 0` solution
      have hforce : ∀ (z : Config N) (i : Fin N),
          force I0 N z i = forceC N z i := fun z i => by
        simpa [I0] using (forceC_eq_wholeI 1 one_pos N z i).symm
      refine ⟨hP.continuousOn, ?_, fun t ht i => hP.position i t ht, ?_⟩
      · intro t ht i j hij
        have hmem := hP.mem_collisionFree t ht i j hij
        rw [show I0.geom = Geometry.whole from rfl] at hmem
        simpa only [Geometry.periods, mem_singleton_iff, sub_eq_zero] using hmem
      · intro t ht i
        have hv := hP.velocity i t ht
        simp only [hforce] at hv
        simpa [w0, trkS1_zeroNoise, noiseAt, I0, wholeI, wholeInteraction] using hv
    have hT'le : (T' : ℝ) ≤ S := by
      have hlt : (T' : ℝ) < ξ.toReal := by
        have := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hfin).2 hT'lt
        rwa [ENNReal.coe_toReal] at this
      dsimp [S, ξr]
      linarith
    have hstay : ∀ t ∈ Icc (0 : ℝ) T', Zsol t ∈ K := by
      intro t ht
      have hb := isSol_zero_bounds (N := N) (T := (T' : ℝ)) (S := S) T'.2 hT'le hS0
        hZsol_sol t ht
      exact hb
    obtain ⟨t, htmem, hnotK⟩ := hexit Zsol hZsol
    exact hnotK (hstay t htmem)
  -- extract a solution at any `T ≥ 0`
  let Tn : ℝ≥0 := ⟨T, hT⟩
  have hTlt : (Tn : ℝ≥0∞) < lifetime I0 w0 z0 := by
    rw [hlife]
    exact ENNReal.coe_lt_top
  obtain ⟨Z, hZ⟩ := exists_solution_of_lt_lifetime hTlt
  refine ⟨Z, ?_⟩
  have hforce : ∀ (z : Config N) (i : Fin N),
      force I0 N z i = forceC N z i := fun z i => by
    simpa [I0] using (forceC_eq_wholeI 1 one_pos N z i).symm
  refine ⟨hZ.continuousOn, ?_, fun t ht i => hZ.position i t ht, ?_⟩
  · intro t ht i j hij
    have hmem := hZ.mem_collisionFree t ht i j hij
    rw [show I0.geom = Geometry.whole from rfl] at hmem
    simpa only [Geometry.periods, mem_singleton_iff, sub_eq_zero] using hmem
  · intro t ht i
    have hv := hZ.velocity i t ht
    simp only [hforce] at hv
    simpa [w0, trkS1_zeroNoise, noiseAt, I0, wholeI, wholeInteraction] using hv

end VPFPChaos.Tracking.S1
