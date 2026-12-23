module
public import RepulsiveChaos.Infra.Convex
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology

theorem mixed_plane_minors_proof (A S : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : PSD A) (hS : PSD S) :
    (∑ i : Fin 3, ∑ j ∈ Finset.Ioi i,
      (A i i * S j j + S i i * A j j - A i j*S j i-S i j*A j i)) =
      (∑ i, A i i) * (∑ j, S j j) - pairTrace A S := by
  have h0 : Finset.Ioi (0 : Fin 3) = {1,2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  simp only [pairTrace, Fin.sum_univ_three, h0, h1, h2, Finset.sum_empty,
    Finset.sum_singleton, Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)))]
  ring

theorem finiteDim_residual_sq {d : ℕ} (v u : Space d) (hv : ‖v‖ = 1) :
    ‖u - (inner ℝ v u) • v‖^2 = ‖u‖^2 - (inner ℝ v u)^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v u,
    norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
  ring

theorem rankOne_sine_proof (v w : Space 3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (∀ u : Space 3, ‖(inner ℝ v u) • v - (inner ℝ w u) • w‖ ≤
      sineAngle v w * ‖u‖) ∧
    (∃ u : Space 3, ‖u‖ = 1 ∧
      ‖(inner ℝ v u) • v - (inner ℝ w u) • w‖ = sineAngle v w) := by
  let c := inner ℝ v w
  have hc : c^2 ≤ 1 := by
    have h := abs_real_inner_le_norm v w
    rw [hv, hw, mul_one] at h
    simpa [sq_abs, c] using (sq_le_sq₀ (abs_nonneg c) zero_le_one).2 h
  have hs : (sineAngle v w)^2 = 1-c^2 :=
    Real.sq_sqrt (sub_nonneg.mpr hc)
  have hs0 : 0 ≤ sineAngle v w := Real.sqrt_nonneg _
  have hnorm (u : Space 3) :
      ‖(inner ℝ v u) • v - (inner ℝ w u) • w‖^2 =
      (inner ℝ v u)^2 + (inner ℝ w u)^2 -
        2*c*(inner ℝ v u)*(inner ℝ w u) := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
      norm_smul, hv, hw, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    dsimp [c]
    ring
  constructor
  · intro u
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs0 (norm_nonneg _))).mp
    rw [hnorm, mul_pow, hs]
    have h := abs_real_inner_le_norm (w-c • v) (u-(inner ℝ v u) • v)
    have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 h
    rw [sq_abs, mul_pow, finiteDim_residual_sq v u hv] at hsq
    have hres : ‖w-c • v‖^2 = 1-c^2 := by
      rw [show c = inner ℝ v w from rfl, finiteDim_residual_sq v w hv, hw]
      norm_num
    rw [hres, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv, real_inner_comm v w] at hsq
    change (inner ℝ w u - inner ℝ v u * c - (c * inner ℝ v u - c * (inner ℝ v u * (1:ℝ)^2)))^2 ≤ _ at hsq
    nlinarith only [hsq]
  · refine ⟨v,hv,?_⟩
    apply le_antisymm
    · apply (sq_le_sq₀ (norm_nonneg _) hs0).mp
      rw [hnorm, hs, real_inner_self_eq_norm_sq, hv, real_inner_comm v w]
      change ((1:ℝ)^2)^2+c^2-2*c*1^2*c ≤ 1-c^2
      ring_nf
      exact le_rfl
    · apply (sq_le_sq₀ hs0 (norm_nonneg _)).mp
      rw [hnorm, hs, real_inner_self_eq_norm_sq, hv, real_inner_comm v w]
      change 1-c^2 ≤ ((1:ℝ)^2)^2+c^2-2*c*1^2*c
      ring_nf
      exact le_rfl

theorem finiteDim_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : PSD A) : A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    exact hA.1 j i
  · intro x
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using
      hA.2 (WithLp.toLp 2 x)

theorem finiteDim_pairTrace {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    pairTrace A B = (A*B).trace := by
  simp [pairTrace, Matrix.trace, Matrix.mul_apply]

theorem finiteDim_amgm {d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosSemidef) :
    (d:ℝ)*A.det^(1/(d:ℝ)) ≤ A.trace := by
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hd |> Nat.pos_of_ne_zero)
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin d => 1)
      hA.isHermitian.eigenvalues (by simp) (by simpa using hd0)
      (fun i _ => hA.eigenvalues_nonneg i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, one_mul] at h
  rw [hA.isHermitian.det_eq_prod_eigenvalues, hA.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [one_div]
  exact le_of_eq_of_le (mul_comm _ _) ((le_div_iff₀ hd0).mp h)

open scoped MatrixOrder in
theorem trace_det_amgm_proof {d : ℕ} (hd : 1 ≤ d)
    (M A : Matrix (Fin d) (Fin d) ℝ) (hM : PSD M) (hA : PSD A) :
    (d : ℝ) * (M.det * A.det) ^ (1/(d:ℝ)) ≤ pairTrace M A := by
  let B := CFC.sqrt M
  have hMp := finiteDim_posSemidef hM
  have hAp := finiteDim_posSemidef hA
  have hB : B.PosSemidef := (Matrix.nonneg_iff_posSemidef).mp (CFC.sqrt_nonneg M)
  have hBB : B*B = M := by
    simpa [B, pow_two] using CFC.sq_sqrt M hMp.nonneg
  have hC : (B*A*B).PosSemidef := by
    simpa only [hB.isHermitian.eq] using hAp.conjTranspose_mul_mul_same B
  have h := finiteDim_amgm hd _ hC
  rw [Matrix.trace_mul_cycle, hBB, ← finiteDim_pairTrace,
    Matrix.det_mul, Matrix.det_mul] at h
  have hdet := congrArg Matrix.det hBB
  rw [Matrix.det_mul] at hdet
  rw [show B.det*A.det*B.det=M.det*A.det by rw [← hdet]; ring] at h
  exact h

theorem finiteDim_psd {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : PSD A := by
  refine ⟨fun i j => ?_, fun x => ?_⟩
  · have h := congrFun (congrFun hA.isHermitian.eq j) i
    simpa using h
  · simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hA.dotProduct_mulVec_nonneg x.ofLp

theorem finiteDim_detRoot_add_pd {d : ℕ} (hd : 1 ≤ d)
    (M A : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosSemidef) (hA : A.PosSemidef)
    (hG : (M+A).PosDef) :
    M.det^(1/(d:ℝ)) + A.det^(1/(d:ℝ)) ≤ (M+A).det^(1/(d:ℝ)) := by
  let G := M+A
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hd |> Nat.pos_of_ne_zero)
  have hg : 0 < G.det := hG.det_pos
  have hInv : G⁻¹.PosSemidef := hG.inv.posSemidef
  have hI : G⁻¹*G=1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.ne')
  have htr := trace_det_amgm_proof hd G⁻¹ M (finiteDim_psd hInv) (finiteDim_psd hM)
  have htr' := trace_det_amgm_proof hd G⁻¹ A (finiteDim_psd hInv) (finiteDim_psd hA)
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    Real.mul_rpow (inv_nonneg.mpr hg.le) hM.det_nonneg,
    Real.inv_rpow hg.le, finiteDim_pairTrace] at htr
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    Real.mul_rpow (inv_nonneg.mpr hg.le) hA.det_nonneg,
    Real.inv_rpow hg.le, finiteDim_pairTrace] at htr'
  have heq : (G⁻¹*M).trace+(G⁻¹*A).trace = d := by
    rw [← Matrix.trace_add, ← Matrix.mul_add, hI, Matrix.trace_one, Fintype.card_fin]
  have hadd := add_le_add htr htr'
  rw [heq] at hadd
  have hsum : (d:ℝ)*((G.det^(1/(d:ℝ)))⁻¹ *
      (M.det^(1/(d:ℝ))+A.det^(1/(d:ℝ)))) ≤ d := by
    convert hadd using 1 <;> ring
  have hpos : 0 < G.det^(1/(d:ℝ)) := Real.rpow_pos_of_pos hg _
  have h' := le_of_mul_le_mul_left (hsum.trans_eq (mul_one _).symm) hd0
  rw [← div_eq_inv_mul] at h'
  simpa using (div_le_iff₀ hpos).mp h'

theorem finiteDim_detRoot_add {d : ℕ} (hd : 1 ≤ d)
    (M A : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosSemidef) (hA : A.PosSemidef) :
    M.det^(1/(d:ℝ))+A.det^(1/(d:ℝ)) ≤ (M+A).det^(1/(d:ℝ)) := by
  let f : ℝ → ℝ := fun t => (M+t • (1 : Matrix (Fin d) (Fin d) ℝ)).det^(1/(d:ℝ)) + A.det^(1/(d:ℝ))
  let g : ℝ → ℝ := fun t => (M+t • (1 : Matrix (Fin d) (Fin d) ℝ)+A).det^(1/(d:ℝ))
  have hf : Continuous f := by
    unfold f
    exact ((Real.continuous_rpow_const (by positivity)).comp
      (continuous_const.add (continuous_id.smul continuous_const)).matrix_det).add continuous_const
  have hg : Continuous g := by
    unfold g
    exact (Real.continuous_rpow_const (by positivity)).comp
      ((continuous_const.add (continuous_id.smul continuous_const)).add continuous_const).matrix_det
  have hle : ∀ᶠ t in 𝓝[Set.Ioi 0] (0:ℝ), f t ≤ g t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hT : (t • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
      Matrix.PosDef.one.smul ht
    have hP : (M+t • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
      rw [add_comm]
      exact hT.add_posSemidef hM
    exact finiteDim_detRoot_add_pd hd _ A hP.posSemidef hA (hP.add_posSemidef hA)
  have h := le_of_tendsto_of_tendsto
    (hf.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0))
    (hg.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)) hle
  simpa [f,g] using h

theorem determinant_superadditive_proof {d : ℕ} (hd : 1 ≤ d)
    (M A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (hM : PSD M) (hA : PSD A) :
    M.det^(1/(d:ℝ)) + A.det^(1/(d:ℝ)) ≤ (M+A).det^(1/(d:ℝ)) := by
  have hMp := finiteDim_posSemidef hM
  have hAp := finiteDim_posSemidef hA
  have hG := hMp.add hAp
  have h := finiteDim_detRoot_add (by omega : 1 ≤ d+1) M A hMp hAp
  let q : ℝ := (d+1:ℕ)/(d:ℝ)
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hd |> Nat.pos_of_ne_zero)
  have hq : 1 ≤ q := by
    dsimp [q]
    apply (le_div_iff₀ hd0).mpr
    push_cast
    linarith
  have he : (1/((d+1:ℕ):ℝ))*q = 1/(d:ℝ) := by
    dsimp [q]
    field_simp
  calc
    _ = (M.det^(1/((d+1:ℕ):ℝ)))^q + (A.det^(1/((d+1:ℕ):ℝ)))^q := by
      rw [← Real.rpow_mul hMp.det_nonneg, ← Real.rpow_mul hAp.det_nonneg, he]
    _ ≤ (M.det^(1/((d+1:ℕ):ℝ)) + A.det^(1/((d+1:ℕ):ℝ)))^q :=
      Real.add_rpow_le_rpow_add (Real.rpow_nonneg hMp.det_nonneg _) (Real.rpow_nonneg hAp.det_nonneg _) hq
    _ ≤ ((M+A).det^(1/((d+1:ℕ):ℝ)))^q :=
      Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg hMp.det_nonneg _) (Real.rpow_nonneg hAp.det_nonneg _)) h (zero_le_one.trans hq)
    _ = _ := by rw [← Real.rpow_mul hG.det_nonneg, he]

end RepulsiveChaos
