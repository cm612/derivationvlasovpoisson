module

public import RieszChaos.ProofsB.S5.Limit.S5LimitAssembly

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace Matrix Interval

namespace RieszChaos

lemma one_particle_det_one_add_le_inv_pow_sum
    (J Jlim : Matrix (Sum (Fin 3) (Fin 3)) (Sum (Fin 3) (Fin 3)) ℝ)
    {X C0 δ N : ℝ} {n : ℕ}
    (hX : 1 ≤ X) (hC0 : 0 ≤ C0) (hN : 1 ≤ N) (hδ : 0 < δ)
    (hJlim : ∀ i j : Sum (Fin 3) (Fin 3), |Jlim i j| ≤ X)
    (hJlim_det : Jlim.det = 1)
    (hclose : ∀ i j : Sum (Fin 3) (Fin 3), |(J - Jlim) i j| ≤ (C0 * N ^ (-δ)) ^ n)
    (hy1 : (C0 * N ^ (-δ)) ^ n ≤ 1)
    (hn : 1000 < (n : ℝ) * δ) :
    |J.det - 1| ≤
      (Fintype.card (Sum (Fin 3) (Fin 3)) : ℝ) *
        (Nat.factorial (Fintype.card (Sum (Fin 3) (Fin 3))) : ℝ) *
        (2 * X) ^ (Fintype.card (Sum (Fin 3) (Fin 3)) - 1) *
        (C0 ^ n * N ^ (-1000 : ℝ)) := by
  let e : Sum (Fin 3) (Fin 3) ≃ Fin (Fintype.card (Sum (Fin 3) (Fin 3))) :=
    Fintype.equivFin _
  let J' : Matrix (Fin (Fintype.card (Sum (Fin 3) (Fin 3))))
      (Fin (Fintype.card (Sum (Fin 3) (Fin 3)))) ℝ := Matrix.reindex e e J
  let Jl' : Matrix (Fin (Fintype.card (Sum (Fin 3) (Fin 3))))
      (Fin (Fintype.card (Sum (Fin 3) (Fin 3)))) ℝ := Matrix.reindex e e Jlim
  have hJlim' : ∀ i j : Fin (Fintype.card (Sum (Fin 3) (Fin 3))), |Jl' i j| ≤ X := by
    intro i j
    change |Jlim (e.symm i) (e.symm j)| ≤ X
    exact hJlim _ _
  have hJlim_det' : Jl'.det = 1 := by
    rw [show Jl' = Matrix.reindex e e Jlim from rfl, Matrix.det_reindex_self e Jlim, hJlim_det]
  have hclose' : ∀ i j : Fin (Fintype.card (Sum (Fin 3) (Fin 3))),
      |(J' - Jl') i j| ≤ (C0 * N ^ (-δ)) ^ n := by
    intro i j
    change |(J - Jlim) (e.symm i) (e.symm j)| ≤ (C0 * N ^ (-δ)) ^ n
    exact hclose _ _
  have h := one_particle_det_one_add_le_inv_pow (d := Fintype.card (Sum (Fin 3) (Fin 3)))
    J' Jl' hX hC0 hN hδ hJlim' hJlim_det' hclose' hy1 hn
  have hdetJ : J'.det = J.det := Matrix.det_reindex_self e J
  rw [hdetJ] at h
  exact h


set_option maxHeartbeats 790000 in
theorem final_one_particle_det_bound
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (i j start : Fin N)
    (Z : Config N) (hstart : start = i ∨ start = j)
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (h₁ : ∀ t : ℕ, ScaledPathDerivInput (signBPrime row N) (signH row N)
      (signB row N) (testedFamily α χ row Φ n s N i j start Z t) 1)
    (hScont : ∀ t : ℕ, ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q z)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hJcont : ∀ t : ℕ, ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q) z)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hBcont : ∀ k : Fin N, ContinuousOn (fun q : ℝ =>
      backgroundPath α χ row Φ n s N i j n k q Z) (Set.Icc (0 : ℝ) (signH row N)))
    (hzero : ∀ t : ℕ, ∀ z : Phase,
      scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) 0 z = z)
    {D1 Kp Kj L : ℝ} (hD1 : 0 ≤ D1) (hKp : 0 ≤ Kp) (hKj : 0 ≤ Kj)
    (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hJbound : ∀ t : ℕ, ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q) z‖ ≤ D1)
    (hpath_geom : ∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z (t + 1)) r z -
        scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z t) r z‖ ≤ Kp * L ^ t)
    (hJ_geom : ∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z -
          fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z t) r) z‖ ≤ Kj * L ^ t)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hLle : L ≤ C0 * (N : ℝ) ^ (-(predictionDelta row)))
    (hy1 : (max 1 (Kj / (1 - L)) * C0 *
      (N : ℝ) ^ (-(predictionDelta row))) ^ n ≤ 1)
    (hn : 1000 < (n : ℝ) * (predictionDelta row))
    (z : Phase) :
    |(clmMatrix (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z n) (signH row N)) z)).det - 1| ≤
      (Fintype.card (Sum (Fin 3) (Fin 3)) : ℝ) *
        (Nat.factorial (Fintype.card (Sum (Fin 3) (Fin 3))) : ℝ) *
        (2 * max 1 D1) ^ (Fintype.card (Sum (Fin 3) (Fin 3)) - 1) *
        ((max 1 (Kj / (1 - L)) * C0) ^ n * (N : ℝ) ^ (-1000 : ℝ)) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hhpos : 0 < h := signH_pos'' row hN
  let δ : ℝ := predictionDelta row
  have hδ : 0 < δ := predictionDelta_pos row hrow
  have hCdet1 : 1 ≤ max 1 (Kj / (1 - L)) := le_max_left _ _
  have hCdetpos : 0 < max 1 (Kj / (1 - L)) := lt_of_lt_of_le zero_lt_one hCdet1
  have hden : 0 < 1 - L := sub_pos.mpr hL1
  have hfac0 : 0 ≤ Kj / (1 - L) := div_nonneg hKj hden.le
  have hCdet_ge : Kj / (1 - L) ≤ max 1 (Kj / (1 - L)) := le_max_right _ _
  obtain ⟨Slim, Jlim, hSlim_tend, hJlim_tend, hJlim_tail, hmatvar, htrace, hdetone⟩ :=
    final_one_particle_limit (α := α) (χ := χ) hχ (row := row) (N := N) hN hrow hd
      Φ n s i j start Z hstart hQ h₁ hScont hJcont hBcont hzero hD1 hKp hKj hL0 hL1
      hJbound hpath_geom hJ_geom
  have hhr : h ∈ Set.Icc (0 : ℝ) h := ⟨hhpos.le, le_rfl⟩
  let Jfin : Matrix (Sum (Fin 3) (Fin 3)) (Sum (Fin 3) (Fin 3)) ℝ :=
    clmMatrix (fderiv ℝ (scaledPath b h
      (testedFamily α χ row Φ n s N i j start Z n) h) z)
  let JlimMat : Matrix (Sum (Fin 3) (Fin 3)) (Sum (Fin 3) (Fin 3)) ℝ :=
    clmMatrix (Jlim h z)
  have hJndiff_norm : ‖fderiv ℝ (scaledPath b h
      (testedFamily α χ row Φ n s N i j start Z n) h) z - Jlim h z‖ ≤
      Kj * L ^ n / (1 - L) := by
    simpa [b, h] using hJlim_tail n h hhr z
  have hn1 : 1 ≤ n := by
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      by_contra hle
      push_neg at hle
      have : (n : ℝ) * δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hδ.le
      linarith
    exact_mod_cast (show 0 < n by exact_mod_cast hn0)
  have hA_nonneg : 0 ≤ C0 * (N : ℝ) ^ (-δ) := by
    have hNr : (0 : ℝ) ≤ (N : ℝ) ^ (-δ) := Real.rpow_nonneg (by positivity) _
    positivity
  have hpow_le : L ^ n ≤ (C0 * (N : ℝ) ^ (-δ)) ^ n :=
    pow_le_pow_left₀ hL0 hLle n
  have hclose_pow : Kj * L ^ n / (1 - L) ≤
      (max 1 (Kj / (1 - L)) * C0 * (N : ℝ) ^ (-δ)) ^ n := by
    have h1 : Kj * L ^ n / (1 - L) = (Kj / (1 - L)) * L ^ n := by ring
    rw [h1]
    have h2 : (Kj / (1 - L)) * L ^ n ≤
        max 1 (Kj / (1 - L)) * (C0 * (N : ℝ) ^ (-δ)) ^ n := by
      exact mul_le_mul hCdet_ge hpow_le (pow_nonneg hL0 n)
        (le_trans hfac0 hCdet_ge)
    have h3 : max 1 (Kj / (1 - L)) * (C0 * (N : ℝ) ^ (-δ)) ^ n ≤
        (max 1 (Kj / (1 - L)) * C0 * (N : ℝ) ^ (-δ)) ^ n := by
      have hCp : max 1 (Kj / (1 - L)) ≤ (max 1 (Kj / (1 - L))) ^ n := by
        simpa using pow_le_pow_right₀ hCdet1 hn1
      calc max 1 (Kj / (1 - L)) * (C0 * (N : ℝ) ^ (-δ)) ^ n
          = max 1 (Kj / (1 - L)) *
              (C0 ^ n * ((N : ℝ) ^ (-δ)) ^ n) := by rw [mul_pow]
        _ ≤ (max 1 (Kj / (1 - L))) ^ n *
              (C0 ^ n * ((N : ℝ) ^ (-δ)) ^ n) := by gcongr
        _ = (max 1 (Kj / (1 - L)) * C0 * (N : ℝ) ^ (-δ)) ^ n := by
            rw [mul_pow, mul_pow]
            ring
    exact h2.trans h3
  have hJlim_norm_le : ‖Jlim h z‖ ≤ D1 := by
    have hnorm_tend : Tendsto (fun t : ℕ => ‖fderiv ℝ (scaledPath b h
        (testedFamily α χ row Φ n s N i j start Z t) h) z‖) atTop (𝓝 ‖Jlim h z‖) := by
      have hcomp := (tendsto_norm (x := Jlim h z)).comp (hJlim_tend h hhr z)
      simpa [b, h, Function.comp_def] using hcomp
    refine le_of_tendsto hnorm_tend ?_
    exact Filter.Eventually.of_forall fun t => by
      simpa [b, h] using hJbound t h hhr z
  have hJlim_entry : ∀ ia ib : Sum (Fin 3) (Fin 3), |JlimMat ia ib| ≤ max 1 D1 := by
    intro ia ib
    have h1 := abs_clmMatrix_le_norm (Jlim h z) ia ib
    have h2 : D1 ≤ max 1 D1 := le_max_right _ _
    exact h1.trans (hJlim_norm_le.trans h2)
  have hJlim_det : JlimMat.det = 1 := by
    simpa [JlimMat] using hdetone h hhr z
  have hclose_mat : ∀ ia ib : Sum (Fin 3) (Fin 3),
      |(Jfin - JlimMat) ia ib| ≤
        (max 1 (Kj / (1 - L)) * C0 *
          (N : ℝ) ^ (-δ)) ^ n := by
    intro ia ib
    have h1 : |(Jfin - JlimMat) ia ib| ≤
        ‖fderiv ℝ (scaledPath b h
          (testedFamily α χ row Φ n s N i j start Z n) h) z - Jlim h z‖ := by
      have := abs_clmMatrix_sub_le_norm
        (fderiv ℝ (scaledPath b h
          (testedFamily α χ row Φ n s N i j start Z n) h) z) (Jlim h z) ia ib
      simpa [Jfin, JlimMat] using this
    exact h1.trans (hJndiff_norm.trans hclose_pow)
  have hbase_rewrite : max 1 (Kj / (1 - L)) * C0 * (N : ℝ) ^ (-δ) =
      (max 1 (Kj / (1 - L)) * C0) * (N : ℝ) ^ (-δ) := by ring
  have hy1' : ((max 1 (Kj / (1 - L)) * C0) *
      (N : ℝ) ^ (-δ)) ^ n ≤ 1 := by
    have hδeq : δ = predictionDelta row := rfl
    rw [hδeq]
    simpa [hbase_rewrite] using hy1
  have hclose_mat' : ∀ ia ib : Sum (Fin 3) (Fin 3),
      |(Jfin - JlimMat) ia ib| ≤
        ((max 1 (Kj / (1 - L)) * C0) * (N : ℝ) ^ (-δ)) ^ n := by
    intro ia ib
    simpa [hbase_rewrite] using hclose_mat ia ib
  have hX1 : 1 ≤ max 1 D1 := le_max_left _ _
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h := one_particle_det_one_add_le_inv_pow_sum Jfin JlimMat hX1
    (mul_nonneg hCdetpos.le hC0) hNr hδ hJlim_entry hJlim_det hclose_mat' hy1'
    (by simpa [δ] using hn)
  simpa [Jfin, b, h, δ] using h


end RieszChaos
