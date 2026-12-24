module
public import RepulsiveChaos.Infra.Convex.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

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

theorem finiteDim_pair_double {m : ℕ} (f : Fin m → Fin m → ℝ)
    (hs : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0) :
    2*(∑ i, ∑ j ∈ Finset.Ioi i, f i j) = ∑ i, ∑ j, f i j := by
  classical
  have hsplit (i j : Fin m) :
      f i j = (if i < j then f i j else 0)+(if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij,not_lt_of_ge hij.le]
    · simp [hz]
    · simp [hji,not_lt_of_ge hji.le]
  have he : (∑ i : Fin m, ∑ j, if j < i then f i j else 0) =
      ∑ i : Fin m, ∑ j, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i]
  have hsum : (∑ i : Fin m, ∑ j, f i j) = ∑ i, ∑ j,
      ((if i < j then f i j else 0)+(if j < i then f i j else 0)) :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hsplit i j))
  rw [hsum]
  simp only [Finset.sum_add_distrib]
  rw [he, two_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    rw [show Finset.Ioi i = Finset.univ.filter (fun j => i < j) from by ext j; simp, Finset.sum_filter]

theorem finiteDim_pair_variance {m : ℕ} (u v : Fin m → ℝ) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (u i-u j)*(v i-v j)) =
      (m:ℝ)*(∑ i, u i*v i) - (∑ i, u i)*(∑ j, v j) := by
  have h := finiteDim_pair_double (fun i j => (u i-u j)*(v i-v j))
    (fun i j => by ring) (fun i => by simp)
  have h' : (∑ i, ∑ j, (u i-u j)*(v i-v j)) =
      2*((m:ℝ)*(∑ i, u i*v i) - (∑ i, u i)*(∑ j, v j)) := by
    have he (i j : Fin m) :
        (u i-u j)*(v i-v j) = u i*v i-u i*v j-(u j*v i)+u j*v j := by ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith [h.trans h']

theorem finiteDim_spaceTime_apply {d : ℕ} (t : ℝ) (x : Space d) (i : Fin (d+1)) :
    spaceTimeVector t x i = Fin.cases t (fun j => x j) i := by
  unfold spaceTimeVector
  simp

theorem cube_det_identity_proof {d m : ℕ} (hm : 1 ≤ m) (V : Fin m → Space d)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.det
      ((∑ i, outerMatrix (spaceTimeVector 1 (V i))) +
        Matrix.of (fun (i j : Fin (d+1)) => Fin.cases (0 : ℝ) (fun a =>
          Fin.cases (0 : ℝ) (fun b => S a b) j) i)) =
    (m : ℝ) * Matrix.det
      ((m : ℝ)⁻¹ • (∑ i, ∑ j ∈ Finset.Ioi i, outerMatrix (V i-V j)) + S) := by
  classical
  let P : Matrix (Fin 1) (Fin 1) ℝ := (m:ℝ) • 1
  let B : Matrix (Fin 1) (Fin d) ℝ := fun _ j => ∑ i, V i j
  let C : Matrix (Fin d) (Fin 1) ℝ := fun i _ => ∑ j, V j i
  let D : Matrix (Fin d) (Fin d) ℝ := (∑ i, outerMatrix (V i))+S
  let e : Fin 1 ⊕ Fin d ≃ Fin (d+1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 d))
  have he₁ (i : Fin 1) : e (Sum.inl i) = 0 := by
    fin_cases i
    rfl
  have he₂ (i : Fin d) : e (Sum.inr i) = i.succ := by
    ext
    simp [e, finSumFinEquiv_apply_right]
  let M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := ((∑ i, outerMatrix (spaceTimeVector 1 (V i))) +
        Matrix.of (fun (i j : Fin (d+1)) => Fin.cases (0 : ℝ) (fun a =>
          Fin.cases (0 : ℝ) (fun b => S a b) j) i))
  have hblock : M.submatrix e e = Matrix.fromBlocks P B C D := by
    ext i j
    cases i <;> cases j <;>
      (first | rw [Matrix.fromBlocks_apply₁₁] | rw [Matrix.fromBlocks_apply₁₂] | rw [Matrix.fromBlocks_apply₂₁] | rw [Matrix.fromBlocks_apply₂₂]) <;>
      simp [Matrix.submatrix, he₁, he₂, M, P, B, C, D, outerMatrix, finiteDim_spaceTime_apply,
        Matrix.sum_apply, Matrix.one_apply]
    exact fun hn => (hn (Subsingleton.elim _ _)).elim
  have hP : P.det = m := by simp [P, Matrix.det_fin_one]
  letI : Invertible P := Matrix.invertibleOfIsUnitDet P (isUnit_iff_ne_zero.mpr
    (by rw [hP]; exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm)))
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm)
  letI : Invertible (m:ℝ) := invertibleOfNonzero hm0
  have hPinv : ⅟P = (m:ℝ)⁻¹ • 1 := by
    rw [Matrix.invOf_eq_nonsing_inv]
    change ((m:ℝ) • (1:Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = _
    rw [Matrix.inv_smul _ _ (by simp), invOf_eq_inv]
    simp
  have hSchur := Matrix.det_fromBlocks₁₁ P B C D
  rw [← hblock, Matrix.det_submatrix_equiv_self, hP, hPinv] at hSchur
  change M.det = _
  rw [hSchur]
  congr 2
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one]
  simp [D, B, C, Matrix.sum_apply, outerMatrix, finiteDim_pair_variance]
  field_simp
  ring

theorem finiteDim_outer_psd {d : ℕ} (v : Space d) :
    (outerMatrix v).PosSemidef := by
  apply finiteDim_posSemidef
  constructor
  · intro i j
    simp [outerMatrix, mul_comm]
  · intro x
    have h : (∑ i, ∑ j, x i * outerMatrix v i j * x j) =
        (∑ i, x i*v i)^2 := by
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [outerMatrix]
      ring
    rw [h]
    positivity

theorem finiteDim_outer_repr {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (v : Space d) :
    star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      outerMatrix v * hA.eigenvectorUnitary =
      outerMatrix (hA.eigenvectorBasis.repr v) := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    star_trivial, Matrix.IsHermitian.eigenvectorUnitary_apply, outerMatrix,
    OrthonormalBasis.repr_apply_apply, PiLp.inner_apply, Real.inner_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem finiteDim_outer_conjugate_sum {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (v : Fin m → Space d) (a : Fin m → ℝ) :
    star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      (∑ i, a i • outerMatrix (v i)) * hA.eigenvectorUnitary =
      ∑ i, a i • outerMatrix (hA.eigenvectorBasis.repr (v i)) := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, finiteDim_outer_repr]

theorem finiteDim_residual_coord_bound (v n : Space 3) (hn : ‖n‖ = 1) :
    ‖v-(inner ℝ v n) • n‖ ≤
      |v 0*n 1|+|v 0*n 2|+|v 1*n 0|+|v 1*n 2|+|v 2*n 0|+|v 2*n 1| := by
  have hr := finiteDim_residual_sq n v hn
  rw [real_inner_comm v n] at hr
  have hcross : ‖WithLp.toLp 2 (crossProduct v.ofLp n.ofLp)‖^2 =
      ‖v‖^2- (inner ℝ v n)^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), EuclideanSpace.inner_eq_star_dotProduct]
    simp only [WithLp.ofLp_toLp, star_trivial, RCLike.re_to_real, cross_dot_cross]
    have hn' : n.ofLp ⬝ᵥ n.ofLp = 1 := by
      rw [← show inner ℝ n n = n.ofLp ⬝ᵥ n.ofLp by rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]]
      simp [real_inner_self_eq_norm_sq, hn]
    rw [hn', mul_one, ← real_inner_self_eq_norm_sq v, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm v.ofLp n.ofLp, pow_two]
  have he : ‖v-(inner ℝ v n) • n‖ =
      ‖WithLp.toLp 2 (crossProduct v.ofLp n.ofLp)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hr.trans hcross.symm)
  rw [he, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  -- Coordinate formula and Euclidean norm bounded by the l1 norm.
  have ht (x y z : ℝ) : Real.sqrt (x^2+y^2+z^2) ≤ |x|+|y|+|z| := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), ← sq_abs x, ← sq_abs y, ← sq_abs z]
    nlinarith only [mul_nonneg (abs_nonneg x) (abs_nonneg y),
      mul_nonneg (abs_nonneg x) (abs_nonneg z), mul_nonneg (abs_nonneg y) (abs_nonneg z)]
  apply (ht _ _ _).trans
  simp [crossProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have h0 := abs_sub (v 1*n 2) (v 2*n 1)
  have h1 := abs_sub (v 2*n 0) (v 0*n 2)
  have h2 := abs_sub (v 0*n 1) (v 1*n 0)
  simp only [abs_mul] at h0 h1 h2
  linarith

theorem finiteDim_coord_cs {m : ℕ} (v n : Fin m → Space 3) (a : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (k l : Fin 3) :
    (∑ i, Real.sqrt (a i)*|v i k*n i l|) ≤
      Real.sqrt ((∑ i, (v i k)^2)*(∑ i, a i*(n i l)^2)) := by
  rw [Real.sqrt_mul (by positivity)]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => |v i k|) (fun i => Real.sqrt (a i)*|n i l|)
  simp only [sq_abs, mul_pow, Real.sq_sqrt (ha _)] at h
  simpa [abs_mul, mul_assoc, mul_comm, mul_left_comm] using h

theorem finiteDim_sqrt_six (x₀ x₁ x₂ x₃ x₄ x₅ : ℝ)
    (h₀ : 0 ≤ x₀) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃)
    (h₄ : 0 ≤ x₄) (h₅ : 0 ≤ x₅) :
    Real.sqrt x₀+Real.sqrt x₁+Real.sqrt x₂+Real.sqrt x₃+Real.sqrt x₄+Real.sqrt x₅ ≤
      Real.sqrt 6 * Real.sqrt (x₀+x₁+x₂+x₃+x₄+x₅) := by
  let f : Fin 6 → ℝ := ![x₀,x₁,x₂,x₃,x₄,x₅]
  have hf : ∀ i, 0 ≤ f i := by intro i; fin_cases i <;> assumption
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ (fun _ : Fin 6 => zero_le_one) hf
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  simp [Fin.sum_univ_succ, f] at h
  convert h using 1 <;> ring

theorem finiteDim_transverse_diagonal {m : ℕ} (v n : Fin m → Space 3)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (hn : ∀ i, ‖n i‖ = 1)
    (hdiag : ∀ k l : Fin 3, k ≠ l → ∑ i, v i k*v i l = 0) :
    let A := ∑ i, outerMatrix (v i)
    let S := ∑ i, a i • outerMatrix (n i)
    (∑ i, Real.sqrt (a i) * ‖v i - (inner ℝ (v i) (n i)) • n i‖) ≤
      Real.sqrt 6 * Real.sqrt ((∑ i, A i i)*(∑ j, S j j)-pairTrace A S) := by
  dsimp only
  let u (k : Fin 3) := ∑ i, (v i k)^2
  let w (k : Fin 3) := ∑ i, a i*(n i k)^2
  have hu k : 0 ≤ u k := by dsimp [u]; positivity
  have hw k : 0 ≤ w k := Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (sq_nonneg _))
  have hrad :
      (∑ i : Fin 3, (∑ x, outerMatrix (v x)) i i) *
      (∑ j : Fin 3, (∑ x, a x • outerMatrix (n x)) j j) -
      pairTrace (∑ x, outerMatrix (v x)) (∑ x, a x • outerMatrix (n x)) =
      u 0*w 1+u 0*w 2+u 1*w 0+u 1*w 2+u 2*w 0+u 2*w 1 := by
    simp only [pairTrace, Fin.sum_univ_three, Matrix.sum_apply, outerMatrix,
      Matrix.smul_apply, smul_eq_mul, ← pow_two, u, w]
    rw [hdiag 0 1 (by decide), hdiag 0 2 (by decide), hdiag 1 0 (by decide),
      hdiag 1 2 (by decide), hdiag 2 0 (by decide), hdiag 2 1 (by decide)]
    ring
  rw [hrad]
  calc
    _ ≤ ∑ i, Real.sqrt (a i) *
        (|v i 0*n i 1|+|v i 0*n i 2|+|v i 1*n i 0|+|v i 1*n i 2|+
          |v i 2*n i 0|+|v i 2*n i 1|) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (finiteDim_residual_coord_bound _ _ (hn i)) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (u 0*w 1)+Real.sqrt (u 0*w 2)+Real.sqrt (u 1*w 0)+
        Real.sqrt (u 1*w 2)+Real.sqrt (u 2*w 0)+Real.sqrt (u 2*w 1) := by
      simp only [mul_add, Finset.sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (finiteDim_coord_cs v n a ha 0 1) (finiteDim_coord_cs v n a ha 0 2))
        (finiteDim_coord_cs v n a ha 1 0)) (finiteDim_coord_cs v n a ha 1 2))
        (finiteDim_coord_cs v n a ha 2 0)) (finiteDim_coord_cs v n a ha 2 1)
    _ ≤ _ := finiteDim_sqrt_six _ _ _ _ _ _ (mul_nonneg (hu _) (hw _))
      (mul_nonneg (hu _) (hw _)) (mul_nonneg (hu _) (hw _))
      (mul_nonneg (hu _) (hw _)) (mul_nonneg (hu _) (hw _)) (mul_nonneg (hu _) (hw _))

theorem transverse_tensor_bound_proof {m : ℕ} (v n : Fin m → Space 3)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (hn : ∀ i, ‖n i‖ = 1) :
    let A := ∑ i, outerMatrix (v i)
    let S := ∑ i, a i • outerMatrix (n i)
    (∑ i, Real.sqrt (a i) * ‖v i - (inner ℝ (v i) (n i)) • n i‖) ≤
      Real.sqrt 6 * Real.sqrt ((∑ i, A i i)*(∑ j, S j j)-pairTrace A S) := by
  classical
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℝ := ∑ i, outerMatrix (v i)
  let S : Matrix (Fin 3) (Fin 3) ℝ := ∑ i, a i • outerMatrix (n i)
  have hA : A.PosSemidef := by
    dsimp [A]
    generalize (Finset.univ : Finset (Fin m)) = t
    induction t using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero (n:=Fin 3) (R:=ℝ))
    | @insert i t hi ih => rw [Finset.sum_insert hi]; exact (finiteDim_outer_psd (v i)).add ih
  let U : Matrix (Fin 3) (Fin 3) ℝ := hA.isHermitian.eigenvectorUnitary
  let b := hA.isHermitian.eigenvectorBasis
  let v' (i : Fin m) := b.repr (v i)
  let n' (i : Fin m) := b.repr (n i)
  let A' : Matrix (Fin 3) (Fin 3) ℝ := ∑ i, outerMatrix (v' i)
  let S' : Matrix (Fin 3) (Fin 3) ℝ := ∑ i, a i • outerMatrix (n' i)
  have hA' : star U*A*U = A' := by
    simpa [U,A,A',v',b] using finiteDim_outer_conjugate_sum hA.isHermitian v (fun _ => 1)
  have hS' : star U*S*U = S' := by
    simpa [U,S,S',n',b] using finiteDim_outer_conjugate_sum hA.isHermitian n a
  have hdiag : A' = Matrix.diagonal hA.isHermitian.eigenvalues := by
    rw [← hA']
    simpa [U, Unitary.conjStarAlgAut_star_apply] using hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hU : U*star U=1 := by
    simpa [U] using Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have htr (T : Matrix (Fin 3) (Fin 3) ℝ) : (star U*T*U).trace=T.trace := by
    rw [Matrix.trace_mul_cycle,hU,one_mul]
  have htrA : A'.trace=A.trace := hA' ▸ htr A
  have htrS : S'.trace=S.trace := hS' ▸ htr S
  have htrAS : pairTrace A' S' = pairTrace A S := by
    rw [finiteDim_pairTrace,finiteDim_pairTrace,← hA',← hS']
    have he : star U * A * U * (star U * S * U) = star U*(A*S)*U := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U (star U), hU, one_mul]
    rw [he,htr]
  have hd : ∀ k l : Fin 3, k ≠ l → ∑ i, v' i k*v' i l = 0 := by
    intro k l hkl
    have h := congrFun (congrFun hdiag k) l
    simpa [A', outerMatrix, Matrix.sum_apply, Matrix.diagonal_apply_ne _ hkl] using h
  have hn' (i : Fin m) : ‖n' i‖ = 1 := by simpa [n', b] using hn i
  have h := finiteDim_transverse_diagonal v' n' a ha hn' hd
  dsimp only at h
  change (∑ i, Real.sqrt (a i) * ‖v' i - (inner ℝ (v' i) (n' i)) • n' i‖) ≤
      Real.sqrt 6 * Real.sqrt (A'.trace*S'.trace-pairTrace A' S') at h
  rw [htrA,htrS,htrAS] at h
  change _ ≤ Real.sqrt 6 * Real.sqrt (A.trace*S.trace-pairTrace A S)
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  dsimp [v',n']
  rw [LinearIsometryEquiv.inner_map_map, ← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]

theorem finiteDim_grid_interval (R p q : ℝ) (hR : 0 < R) (hpq : p ≤ q)
    (hw : q-p ≤ R/4) :
    ∃ K : Set ℝ, MeasurableSet K ∧ ENNReal.ofReal (3*R/4) ≤ volume K ∧
      ∀ y ∈ K, 0 ≤ y ∧ y < R ∧
        ⌊(p-y)/R⌋ = ⌊(q-y)/R⌋ := by
  let k : ℤ := ⌊p/R⌋
  let t : ℝ := p-R*k
  let w := q-p
  have ht0 : 0 ≤ t := by
    have h := (le_div_iff₀ hR).mp (Int.floor_le (p/R))
    dsimp [t,k]
    linarith
  have htR : t < R := by
    have h := (div_lt_iff₀ hR).mp (Int.lt_floor_add_one (p/R))
    dsimp [t,k]
    nlinarith
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hp : p = R*k+t := by dsimp [t]; ring
  have hq : q = R*k+t+w := by dsimp [t,w]; ring
  have hfloor1 (y : ℝ) (hy0 : t+w-R < y) (hy1 : y < t) :
      ⌊(p-y)/R⌋ = ⌊(q-y)/R⌋ := by
    have h1 : ⌊(p-y)/R⌋ = k := by
      apply Int.floor_eq_iff.mpr
      constructor
      · apply (le_div_iff₀ hR).mpr; rw [hp]; nlinarith
      · apply (div_lt_iff₀ hR).mpr; rw [hp]; nlinarith
    have h2 : ⌊(q-y)/R⌋ = k := by
      apply Int.floor_eq_iff.mpr
      constructor
      · apply (le_div_iff₀ hR).mpr; rw [hq]; nlinarith
      · apply (div_lt_iff₀ hR).mpr; rw [hq]; nlinarith
    exact h1.trans h2.symm
  have hfloor2 (y : ℝ) (hy0 : t+w < y) (hy1 : y < R) :
      ⌊(p-y)/R⌋ = ⌊(q-y)/R⌋ := by
    have h1 : ⌊(p-y)/R⌋ = k-1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor
      · apply (le_div_iff₀ hR).mpr; rw [hp]; nlinarith
      · apply (div_lt_iff₀ hR).mpr; rw [hp]; nlinarith
    have h2 : ⌊(q-y)/R⌋ = k-1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor
      · apply (le_div_iff₀ hR).mpr; rw [hq]; nlinarith
      · apply (div_lt_iff₀ hR).mpr; rw [hq]; nlinarith
    exact h1.trans h2.symm
  by_cases h : t+w ≤ R
  · refine ⟨Ioo 0 t ∪ Ioo (t+w) R, measurableSet_Ioo.union measurableSet_Ioo, ?_, ?_⟩
    · have hdis : Disjoint (Ioo 0 t) (Ioo (t+w) R) := by
        apply Set.disjoint_left.mpr
        intro y hy hy'
        exact (not_lt_of_ge (by linarith [hy.2,hw0])) hy'.1
      rw [measure_union hdis measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by dsimp [w] at *; linarith)
    · intro y hy
      rcases hy with hy|hy
      · exact ⟨hy.1.le,hy.2.trans htR,hfloor1 y (by linarith [hy.1]) hy.2⟩
      · exact ⟨by linarith [hy.1],hy.2,hfloor2 y hy.1 hy.2⟩
  · refine ⟨Ioo (t+w-R) t, measurableSet_Ioo, ?_, ?_⟩
    · rw [Real.volume_Ioo]
      exact ENNReal.ofReal_le_ofReal (by dsimp [w] at *; linarith)
    · intro y hy
      exact ⟨by linarith [hy.1],hy.2.trans htR,hfloor1 y hy.1 hy.2⟩

theorem finiteDim_coord_abs_le {d : ℕ} (z : Space d) (i : Fin d) :
    |z i| ≤ ‖z‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.single_le_sum (f := fun k => ‖z k‖^2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)

theorem grid_translation_mass_proof (R : ℝ) (hR : 0 < R) (m : ℕ) (hm : 1 ≤ m)
    (x : Fin m → Space 3)
    (hdiam : ∀ i j, ‖x i - x j‖ ≤ R/4) :
    volume {y : Space 3 | (∀ i, 0 ≤ y i ∧ y i < R) ∧
      ∀ i j, cubeIndex R y (x i) = cubeIndex R y (x j)} ≥
      ENNReal.ofReal (R^3/4) := by
  classical
  letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  have h1 (k : Fin 3) : ∃ K : Set ℝ, MeasurableSet K ∧ ENNReal.ofReal (3*R/4) ≤ volume K ∧
      ∀ y ∈ K, (0 ≤ y ∧ y < R) ∧ ∀ i j : Fin m,
        ⌊(x i k-y)/R⌋ = ⌊(x j k-y)/R⌋ := by
    let F := Finset.univ.image (fun i : Fin m => x i k)
    have hF : F.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
    let p := F.min' hF
    let q := F.max' hF
    have hp : ∀ i, p ≤ x i k := fun i => Finset.min'_le F _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have hq : ∀ i, x i k ≤ q := fun i => Finset.le_max' F _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have hp' : p ∈ F := Finset.min'_mem F hF
    have hq' : q ∈ F := Finset.max'_mem F hF
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hp'
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hq'
    have hw : q-p ≤ R/4 := by
      have h := (finiteDim_coord_abs_le (x j - x i) k).trans (hdiam j i)
      exact (le_abs_self (q-p)).trans (by simpa [←hi,←hj] using h)
    obtain ⟨K,hKm,hKv,hK⟩ := finiteDim_grid_interval R p q hR ((hp i).trans (hq i)) hw
    refine ⟨K,hKm,hKv,fun y hy => ?_⟩
    obtain ⟨hy0,hyR,he⟩ := hK y hy
    refine ⟨⟨hy0,hyR⟩,fun i j => ?_⟩
    have hf (i : Fin m) : ⌊(p-y)/R⌋ = ⌊(x i k-y)/R⌋ := le_antisymm
      (Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right (hp i) _) hR.le))
      (he ▸ Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right (hq i) _) hR.le))
    exact (hf i).symm.trans (hf j)
  choose K hKm hKv hK using h1
  let B : Set (Fin 3 → ℝ) := univ.pi K
  have hBm : MeasurableSet B := MeasurableSet.pi (to_countable _) (fun i _ => hKm i)
  have hsubset : WithLp.ofLp ⁻¹' B ⊆
      {y : Space 3 | (∀ i, 0 ≤ y i ∧ y i < R) ∧
        ∀ i j, cubeIndex R y (x i) = cubeIndex R y (x j)} := by
    intro y hy
    have hyK (k : Fin 3) : y k ∈ K k := hy k (mem_univ _)
    refine ⟨fun k => (hK k _ (hyK k)).1, fun i j => ?_⟩
    funext k
    exact (hK k _ (hyK k)).2 i j
  refine le_trans ?_ (measure_mono hsubset)
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hBm.nullMeasurableSet,
    volume_pi, Measure.pi_pi]
  calc
    _ ≤ ∏ k : Fin 3, ENNReal.ofReal (3*R/4) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [show 0 ≤ R^3 by positivity])
    _ ≤ _ := Finset.prod_le_prod' fun k _ => hKv k

end RepulsiveChaos
