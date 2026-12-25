module

public import RieszChaos.ProofsB.I1Compare.Moments

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.I1

attribute [local instance] Classical.propDecidable

open RieszChaos
open RieszChaos.ProofsB

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {W : H → Ω → ℝ}
lemma measurable_coordMap (hW : IsonormalProcess μ W) {m : ℕ} {d : Fin m → H} :
    Measurable (fun ω (i : Fin m) => W (d i) ω) :=
  measurable_pi_iff.mpr fun i => hW.measurable_coord (d i)

lemma measurePreserving_coordMap (hW : IsonormalProcess μ W) {m : ℕ}
    {d : Fin m → H} (hd : Orthonormal ℝ d) :
    MeasurePreserving (fun ω (i : Fin m) => W (d i) ω) μ (unitGaussPi m) :=
  ⟨measurable_coordMap hW (d := d), orthonormal_coord_law_pi hW hd⟩

lemma integral_Sfun_comp (hW : IsonormalProcess μ W) {m : ℕ}
    {d : Fin m → H} (hd : Orthonormal ℝ d) (G : (Fin m → ℝ) → ℝ)
    (hG : AEStronglyMeasurable G (unitGaussPi m)) :
    ∫ ω, G (fun i : Fin m => W (d i) ω) ∂μ =
      ∫ x : Fin m → ℝ, G x ∂(unitGaussPi m) := by
  have hmp := measurePreserving_coordMap hW hd
  have hmeas : AEStronglyMeasurable G
      (Measure.map (fun ω (i : Fin m) => W (d i) ω) μ) := by
    rw [hmp.map_eq]
    exact hG
  have h := integral_map hmp.measurable.aemeasurable hmeas
  rw [hmp.map_eq] at h
  exact h.symm

lemma integrable_Sfun_comp_iff (hW : IsonormalProcess μ W) {m : ℕ}
    {d : Fin m → H} (hd : Orthonormal ℝ d) (G : (Fin m → ℝ) → ℝ)
    (hG : AEStronglyMeasurable G (unitGaussPi m)) :
    Integrable (fun ω => G (fun i : Fin m => W (d i) ω)) μ ↔
      Integrable G (unitGaussPi m) :=
  (measurePreserving_coordMap hW hd).integrable_comp hG

/-- Second moment of a diagonal finite second chaos along an orthonormal family
of an isonormal process. -/
lemma diagonal_secondChaos_second_moment (hW : IsonormalProcess μ W) {m : ℕ}
    {d : Fin m → H} (hd : Orthonormal ℝ d) (ν : Fin m → ℝ) :
    ∫ ω, (∑ i : Fin m, ν i * ((W (d i) ω) ^ 2 - 1)) ^ 2 ∂μ =
      unitSecondChaosSecondMoment * ∑ i : Fin m, (ν i) ^ 2 := by
  have hG : AEStronglyMeasurable (fun x : Fin m → ℝ => (Sfun ν x) ^ 2)
      (unitGaussPi m) := by
    have hcont : Continuous fun x : Fin m → ℝ => (Sfun ν x) ^ 2 := by
      unfold Sfun Zfun
      fun_prop
    exact hcont.aestronglyMeasurable
  have h := integral_Sfun_comp hW hd (fun x : Fin m → ℝ => (Sfun ν x) ^ 2) hG
  unfold Sfun Zfun at h
  rw [h]
  exact (Sfun_moments m ν).2.2.1

/-- Integrability and fourth-moment bound of a diagonal finite second chaos
along an orthonormal family of an isonormal process. -/
lemma diagonal_secondChaos_fourth_le (hW : IsonormalProcess μ W) {m : ℕ}
    {d : Fin m → H} (hd : Orthonormal ℝ d) (ν : Fin m → ℝ) :
    Integrable (fun ω => (∑ i : Fin m, ν i * ((W (d i) ω) ^ 2 - 1)) ^ 4) μ ∧
    (∫ ω, (∑ i : Fin m, ν i * ((W (d i) ω) ^ 2 - 1)) ^ 4 ∂μ) ≤
      secondChaosFourthConst * (∑ i : Fin m, (ν i) ^ 2) ^ 2 := by
  have hGcont : Continuous fun x : Fin m → ℝ => (Sfun ν x) ^ 4 := by
    unfold Sfun Zfun
    fun_prop
  have hG : AEStronglyMeasurable (fun x : Fin m → ℝ => (Sfun ν x) ^ 4)
      (unitGaussPi m) := hGcont.aestronglyMeasurable
  have hintG := (Sfun_moments m ν).1 4 (by norm_num) (by norm_num)
  have hint : Integrable
      (fun ω : Ω => (Sfun ν (fun i : Fin m => W (d i) ω)) ^ 4) μ :=
    (integrable_Sfun_comp_iff hW hd _ hG).2 hintG
  have hfun : (fun ω : Ω => (Sfun ν (fun i : Fin m => W (d i) ω)) ^ 4) =
      fun ω => (∑ i : Fin m, ν i * ((W (d i) ω) ^ 2 - 1)) ^ 4 := by
    funext ω
    simp [Sfun, Zfun]
  rw [hfun] at hint
  refine ⟨hint, ?_⟩
  have h := integral_Sfun_comp hW hd (fun x : Fin m → ℝ => (Sfun ν x) ^ 4) hG
  have h' : (∫ ω : Ω, (∑ i : Fin m, ν i * ((W (d i) ω) ^ 2 - 1)) ^ 4 ∂μ) =
      ∫ x : Fin m → ℝ, (Sfun ν x) ^ 4 ∂(unitGaussPi m) := by
    simpa [Sfun, Zfun] using h
  rw [h']
  exact (Sfun_moments m ν).2.2.2

/-! ### Finite-dimensional spectral decomposition of a symmetric matrix -/

lemma inner_orthonormal_sum_smul {ι : Type*} [Fintype ι] {v : ι → H}
    (hv : Orthonormal ℝ v) (a : ι → ℝ) (i : ι) :
    ⟪v i, ∑ j : ι, a j • v j⟫_ℝ = a i := by
  classical
  rw [inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_smul_right, orthonormal_iff_ite.mp hv i i]
    simp
  · intro j _ hji
    rw [real_inner_smul_right, orthonormal_iff_ite.mp hv i j, if_neg (Ne.symm hji)]
    simp
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma orthonormal_sum_smul_self {ι : Type*} [Fintype ι] {v : ι → H}
    (hv : Orthonormal ℝ v) (a : ι → ℝ) :
    ∑ i : ι, ⟪v i, ∑ j : ι, a j • v j⟫_ℝ • v i = ∑ j : ι, a j • v j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_orthonormal_sum_smul hv a i]

lemma matrix_eq_eigen_expansion {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.IsHermitian) (i j : Fin d) :
    M i j = ∑ k : Fin d, hM.eigenvalues k * (hM.eigenvectorBasis k).ofLp i *
      (hM.eigenvectorBasis k).ofLp j := by
  let u := hM.eigenvectorBasis
  let x : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ j
  have hx_coord : x.ofLp = Pi.single j (1 : ℝ) := by
    simp [x, EuclideanSpace.basisFun_apply]
  have hcoeff : ∀ k : Fin d, (u.repr x).ofLp k = (u k).ofLp j := by
    intro k
    rw [OrthonormalBasis.repr_apply_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [hx_coord]
  have hrepr : ∑ k : Fin d, (u.repr x).ofLp k • u k = x := u.sum_repr x
  have hEig : ∀ k : Fin d, Matrix.toEuclideanLin M (u k) = hM.eigenvalues k • u k := by
    intro k
    ext r
    have hk := congrFun (hM.mulVec_eigenvectorBasis k) r
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hk
  have hMx : Matrix.toEuclideanLin M x =
      ∑ k : Fin d, (u k).ofLp j • Matrix.toEuclideanLin M (u k) := by
    conv_lhs => rw [← hrepr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hcoeff k]
  have hMx' : Matrix.toEuclideanLin M x =
      ∑ k : Fin d, (u k).ofLp j • (hM.eigenvalues k • u k) := by
    rw [hMx]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hEig k]
  let P : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v.ofLp i
      map_add' := by intro a b; simp
      map_smul' := by intro c a; simp }
  have hPapply : ∀ v : EuclideanSpace ℝ (Fin d), P v = v.ofLp i := fun _ => rfl
  have hcoord := congrArg P hMx'
  have hL : P (Matrix.toEuclideanLin M x) = M i j := by
    change (Matrix.toEuclideanLin M x).ofLp i = M i j
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hx_coord]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hxj
      simp [Ne.symm hxj]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hR : P (∑ k : Fin d, (u k).ofLp j • (hM.eigenvalues k • u k)) =
      ∑ k : Fin d, hM.eigenvalues k * (u k).ofLp i * (u k).ofLp j := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, hPapply (u k), smul_eq_mul, smul_eq_mul]
    ring
  rw [hR, hL] at hcoord
  simpa [u] using hcoord

/-- Diagonal decomposition of a symmetric matrix in a finite-dimensional
orthonormal basis: the finite second chaos of the matrix equals the diagonal
second chaos in the eigenbasis. -/
lemma exists_diagonal_chaos_of_matrix {d : ℕ} (v : Fin d → H)
    (hv : Orthonormal ℝ v) (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) :
    ∃ (e : Fin d → H) (ν : Fin d → ℝ),
      Orthonormal ℝ e ∧
      (∀ k : Fin d, e k = ∑ i : Fin d, ⟪v i, e k⟫_ℝ • v i) ∧
      (∀ i j : Fin d, M i j =
        ∑ k : Fin d, ν k * ⟪v i, e k⟫_ℝ * ⟪v j, e k⟫_ℝ) ∧
      (∀ i : Fin d, v i = ∑ k : Fin d, ⟪e k, v i⟫_ℝ • e k) := by
  classical
  let u := hM.eigenvectorBasis
  let ν : Fin d → ℝ := hM.eigenvalues
  let e : Fin d → H := fun k => ∑ i : Fin d, (u k).ofLp i • v i
  have he_coeff : ∀ (k i : Fin d), ⟪v i, e k⟫_ℝ = (u k).ofLp i := by
    intro k i
    have h := inner_orthonormal_sum_smul hv (fun j : Fin d => (u k).ofLp j) i
    simpa [e] using h
  have he_orth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro k l
    have hinner : ⟪e k, e l⟫_ℝ =
        ∑ i : Fin d, (u k).ofLp i * (u l).ofLp i := by
      simp only [e]
      calc ⟪∑ i : Fin d, (u k).ofLp i • v i,
            ∑ j : Fin d, (u l).ofLp j • v j⟫_ℝ
          = ∑ i : Fin d, ⟪(u k).ofLp i • v i,
              ∑ j : Fin d, (u l).ofLp j • v j⟫_ℝ := by
            rw [sum_inner]
        _ = ∑ i : Fin d, ∑ j : Fin d,
              ⟪(u k).ofLp i • v i, (u l).ofLp j • v j⟫_ℝ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [inner_sum]
        _ = ∑ i : Fin d, ∑ j : Fin d,
              ((u k).ofLp i * (u l).ofLp j) * ⟪v i, v j⟫_ℝ := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [real_inner_smul_left, real_inner_smul_right]
            ring
        _ = ∑ i : Fin d, (u k).ofLp i * (u l).ofLp i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · rw [orthonormal_iff_ite.mp hv i i]; simp
            · intro j _ hji
              rw [orthonormal_iff_ite.mp hv i j, if_neg (Ne.symm hji)]
              ring
            · intro hi
              exact absurd (Finset.mem_univ i) hi
    rw [hinner]
    have hu_inner : ⟪u k, u l⟫_ℝ =
        ∑ i : Fin d, (u k).ofLp i * (u l).ofLp i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [RCLike.inner_apply, mul_comm]
    rw [← hu_inner, orthonormal_iff_ite.mp u.orthonormal k l]
  have he_exp : ∀ k : Fin d, e k = ∑ i : Fin d, ⟪v i, e k⟫_ℝ • v i := by
    intro k
    have : ∑ i : Fin d, ⟪v i, e k⟫_ℝ • v i =
        ∑ i : Fin d, (u k).ofLp i • v i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he_coeff k i]
    rw [this]
  have hMdiag : ∀ i j : Fin d, M i j =
      ∑ k : Fin d, ν k * ⟪v i, e k⟫_ℝ * ⟪v j, e k⟫_ℝ := by
    intro i j
    have hsum : ∑ k : Fin d, ν k * ⟪v i, e k⟫_ℝ * ⟪v j, e k⟫_ℝ =
        ∑ k : Fin d, hM.eigenvalues k * (u k).ofLp i * (u k).ofLp j := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [he_coeff k i, he_coeff k j]
    rw [hsum]
    simpa [u, ν] using matrix_eq_eigen_expansion M hM i j
  have he_v_coeff : ∀ (k i : Fin d), ⟪e k, v i⟫_ℝ = (u k).ofLp i := by
    intro k i
    simp only [e]
    rw [sum_inner]
    rw [Finset.sum_eq_single i]
    · rw [real_inner_smul_left, orthonormal_iff_ite.mp hv i i]
      simp
    · intro j _ hji
      rw [real_inner_smul_left, orthonormal_iff_ite.mp hv j i, if_neg hji]
      simp
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hu_orth : ∀ j l : Fin d,
      (∑ k : Fin d, (u k).ofLp l * (u k).ofLp j) =
        if l = j then (1 : ℝ) else 0 := by
    intro j l
    let x : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ j
    let P : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
      { toFun := fun y => y.ofLp l
        map_add' := by intro a b; simp
        map_smul' := by intro c a; simp }
    have hP : ∀ y : EuclideanSpace ℝ (Fin d), P y = y.ofLp l := fun _ => rfl
    have hrepr := u.sum_repr x
    have hcoeff : ∀ k : Fin d, (u.repr x).ofLp k = (u k).ofLp j := by
      intro k
      rw [OrthonormalBasis.repr_apply_apply]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [x, EuclideanSpace.basisFun_apply]
    have hx := congrArg P hrepr
    rw [map_sum] at hx
    have hleft : P x = if l = j then (1 : ℝ) else 0 := by
      rw [hP]
      simp [x, EuclideanSpace.basisFun_apply]
    have hright : ∑ k : Fin d, P ((u.repr x).ofLp k • u k) =
        ∑ k : Fin d, (u k).ofLp j * (u k).ofLp l := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hcoeff k, hP (u k), smul_eq_mul]
    rw [hright, hleft] at hx
    rw [← hx]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have he_span : ∀ i : Fin d, v i = ∑ k : Fin d, ⟪e k, v i⟫_ℝ • e k := by
    intro i
    symm
    calc ∑ k : Fin d, ⟪e k, v i⟫_ℝ • e k
        = ∑ k : Fin d, (u k).ofLp i •
            ∑ j : Fin d, (u k).ofLp j • v j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [he_v_coeff k i]
      _ = ∑ k : Fin d, ∑ j : Fin d,
            ((u k).ofLp i * (u k).ofLp j) • v j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_smul]
      _ = ∑ j : Fin d, ∑ k : Fin d,
            ((u k).ofLp i * (u k).ofLp j) • v j := Finset.sum_comm
      _ = ∑ j : Fin d,
            (∑ k : Fin d, (u k).ofLp i * (u k).ofLp j) • v j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_smul]
      _ = ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) • v j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hu_orth j i]
      _ = v i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            rw [if_neg (Ne.symm hji)]
            simp
          · intro hi
            exact absurd (Finset.mem_univ i) hi
  exact ⟨e, ν, he_orth, he_exp, hMdiag, he_span⟩


end RieszChaos.I1
