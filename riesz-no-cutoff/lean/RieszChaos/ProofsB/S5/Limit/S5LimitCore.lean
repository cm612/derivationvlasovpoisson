module

public import RieszChaos.ProofsB.S5.S5DerivPropagate
public import Mathlib.LinearAlgebra.Basis.Prod

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace Matrix Interval

namespace RieszChaos

noncomputable def posBasis : Module.Basis (Fin 3) ℝ Pos :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

lemma posBasis_apply (i : Fin 3) : posBasis i = sureBasis i := by
  rw [posBasis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]; rfl

noncomputable def phaseBasis : Module.Basis (Sum (Fin 3) (Fin 3)) ℝ Phase :=
  posBasis.prod posBasis

lemma phaseBasis_inl (i : Fin 3) : phaseBasis (Sum.inl i) = (sureBasis i, 0) := by
  simp [phaseBasis, posBasis_apply]

lemma phaseBasis_inr (i : Fin 3) : phaseBasis (Sum.inr i) = (0, sureBasis i) := by
  simp [phaseBasis, posBasis_apply]

noncomputable def phaseCoordB (a : Sum (Fin 3) (Fin 3)) : Phase →L[ℝ] ℝ :=
  (phaseBasis.coord a).toContinuousLinearMap


lemma phaseCoordB_apply (a : Sum (Fin 3) (Fin 3)) (z : Phase) :
    phaseCoordB a z = phaseBasis.repr z a := rfl


lemma phaseCoordB_inl_apply (i : Fin 3) (z : Phase) :
    phaseCoordB (Sum.inl i) z = z.1.ofLp i := by
  rw [phaseCoordB_apply]
  simp [phaseBasis, posBasis, EuclideanSpace.basisFun_repr]


lemma phaseCoordB_inr_apply (i : Fin 3) (z : Phase) :
    phaseCoordB (Sum.inr i) z = z.2.ofLp i := by
  rw [phaseCoordB_apply]
  simp [phaseBasis, posBasis, EuclideanSpace.basisFun_repr]


noncomputable def clmMatrix (K : Phase →L[ℝ] Phase) :
    Matrix (Sum (Fin 3) (Fin 3)) (Sum (Fin 3) (Fin 3)) ℝ :=
  LinearMap.toMatrix phaseBasis phaseBasis K.toLinearMap


lemma clmMatrix_apply (K : Phase →L[ℝ] Phase) (a b : Sum (Fin 3) (Fin 3)) :
    clmMatrix K a b = phaseCoordB a (K (phaseBasis b)) := by
  rw [clmMatrix, LinearMap.toMatrix_apply]
  rfl


lemma clmMatrix_comp (A B : Phase →L[ℝ] Phase) :
    clmMatrix (A.comp B) = clmMatrix A * clmMatrix B := by
  rw [clmMatrix, clmMatrix, clmMatrix]
  have h : (A.comp B).toLinearMap = A.toLinearMap ∘ₗ B.toLinearMap := rfl
  rw [h, LinearMap.toMatrix_comp phaseBasis phaseBasis phaseBasis]


lemma clmMatrix_deriv_entry {K : ℝ → Phase →L[ℝ] Phase} {K' : Phase →L[ℝ] Phase}
    {s : Set ℝ} {u : ℝ} (hK : HasDerivWithinAt K K' s u)
    (a b : Sum (Fin 3) (Fin 3)) :
    HasDerivWithinAt (fun r : ℝ => clmMatrix (K r) a b) (clmMatrix K' a b) s u := by
  have h1 : HasDerivWithinAt (fun r : ℝ => K r (phaseBasis b))
      (K' (phaseBasis b)) s u :=
    ((ContinuousLinearMap.apply ℝ Phase (phaseBasis b)).hasFDerivAt.comp_hasDerivWithinAt u hK)
  have h2 : HasDerivWithinAt (fun r : ℝ => phaseCoordB a (K r (phaseBasis b)))
      (phaseCoordB a (K' (phaseBasis b))) s u :=
    (phaseCoordB a).hasFDerivAt.comp_hasDerivWithinAt u h1
  simpa only [clmMatrix_apply] using h2


lemma clmMatrix_sub (A B : Phase →L[ℝ] Phase) :
    clmMatrix (A - B) = clmMatrix A - clmMatrix B := by
  ext a b
  rw [clmMatrix_apply, Matrix.sub_apply, clmMatrix_apply, clmMatrix_apply]
  have hsub : (A - B) (phaseBasis b) = A (phaseBasis b) - B (phaseBasis b) := rfl
  rw [hsub, map_sub]


lemma clmMatrix_id : clmMatrix (ContinuousLinearMap.id ℝ Phase) = 1 := by
  ext a b
  rw [clmMatrix_apply, Matrix.one_apply]
  rcases a with i | i <;> rcases b with j | j <;>
    simp [phaseCoordB_inl_apply, phaseCoordB_inr_apply, phaseBasis_inl, phaseBasis_inr,
      sureBasis]


lemma continuousOn_clmMatrix_entry {K : ℝ → Phase →L[ℝ] Phase} {s : Set ℝ}
    (hK : ContinuousOn K s) (a b : Sum (Fin 3) (Fin 3)) :
    ContinuousOn (fun r : ℝ => clmMatrix (K r) a b) s := by
  have h1 : ContinuousOn (fun r : ℝ => K r (phaseBasis b)) s :=
    ((ContinuousLinearMap.apply ℝ Phase (phaseBasis b)).continuous).comp_continuousOn hK
  have h2 : ContinuousOn (fun r : ℝ => phaseCoordB a (K r (phaseBasis b))) s :=
    (phaseCoordB a).continuous.comp_continuousOn h1
  simpa only [clmMatrix_apply] using h2


lemma norm_sureBasis_le_one (i : Fin 3) : ‖sureBasis i‖ ≤ 1 := by
  rw [sureBasis]
  simp [EuclideanSpace.norm_eq]


lemma norm_phaseBasis_le_one (a : Sum (Fin 3) (Fin 3)) : ‖phaseBasis a‖ ≤ 1 := by
  rcases a with i | i
  · rw [phaseBasis_inl]
    simp [Prod.norm_def, norm_sureBasis_le_one]
  · rw [phaseBasis_inr]
    simp [Prod.norm_def, norm_sureBasis_le_one]


lemma norm_phaseCoordB_le_one (a : Sum (Fin 3) (Fin 3)) : ‖phaseCoordB a‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun z => ?_)
  rw [Real.norm_eq_abs, one_mul]
  rcases a with i | i
  · rw [phaseCoordB_inl_apply]
    have h1 : |z.1.ofLp i| ≤ ‖z.1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (β := fun _ : Fin 3 => ℝ) z.1 i
    exact h1.trans (norm_fst_le z)
  · rw [phaseCoordB_inr_apply]
    have h1 : |z.2.ofLp i| ≤ ‖z.2‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (β := fun _ : Fin 3 => ℝ) z.2 i
    exact h1.trans (norm_snd_le z)


lemma abs_clmMatrix_sub_le_norm (A B : Phase →L[ℝ] Phase)
    (a b : Sum (Fin 3) (Fin 3)) :
    |clmMatrix A a b - clmMatrix B a b| ≤ ‖A - B‖ := by
  have hsub : clmMatrix A a b - clmMatrix B a b = clmMatrix (A - B) a b := by
    rw [clmMatrix_sub, Matrix.sub_apply]
  rw [hsub, clmMatrix_apply, ← Real.norm_eq_abs]
  have h1 : ‖phaseCoordB a ((A - B) (phaseBasis b))‖ ≤
      ‖phaseCoordB a‖ * ‖(A - B) (phaseBasis b)‖ :=
    ContinuousLinearMap.le_opNorm (phaseCoordB a) _
  have h2 : ‖(A - B) (phaseBasis b)‖ ≤ ‖A - B‖ * ‖phaseBasis b‖ :=
    ContinuousLinearMap.le_opNorm (A - B) _
  have hc := norm_phaseCoordB_le_one a
  have hb := norm_phaseBasis_le_one b
  have hAn : 0 ≤ ‖A - B‖ := norm_nonneg _
  have h2' : ‖(A - B) (phaseBasis b)‖ ≤ ‖A - B‖ * 1 := by
    calc ‖(A - B) (phaseBasis b)‖ ≤ ‖A - B‖ * ‖phaseBasis b‖ := h2
      _ ≤ ‖A - B‖ * 1 := by gcongr
  calc ‖phaseCoordB a ((A - B) (phaseBasis b))‖
      ≤ ‖phaseCoordB a‖ * ‖(A - B) (phaseBasis b)‖ := h1
    _ ≤ 1 * (‖A - B‖ * 1) := by gcongr
    _ = ‖A - B‖ := by ring


lemma abs_clmMatrix_le_norm (A : Phase →L[ℝ] Phase)
    (a b : Sum (Fin 3) (Fin 3)) : |clmMatrix A a b| ≤ ‖A‖ := by
  rw [clmMatrix_apply, ← Real.norm_eq_abs]
  have h1 : ‖phaseCoordB a (A (phaseBasis b))‖ ≤
      ‖phaseCoordB a‖ * ‖A (phaseBasis b)‖ := ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖A (phaseBasis b)‖ ≤ ‖A‖ * 1 := by
    calc ‖A (phaseBasis b)‖ ≤ ‖A‖ * ‖phaseBasis b‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖A‖ * 1 := by gcongr; exact norm_phaseBasis_le_one b
  have hc := norm_phaseCoordB_le_one a
  calc ‖phaseCoordB a (A (phaseBasis b))‖
      ≤ ‖phaseCoordB a‖ * ‖A (phaseBasis b)‖ := h1
    _ ≤ 1 * (‖A‖ * 1) := by gcongr
    _ = ‖A‖ := by ring


lemma clm_add_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A B : E →L[ℝ] F) (x : E) :
    (A + B) x = A x + B x := rfl


lemma clm_smul_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (A : E →L[ℝ] F) (x : E) :
    (c • A) x = c • A x := rfl


lemma clm_sum_apply {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (A : ι → E →L[ℝ] F) (x : E) :
    (∑ k ∈ s, A k) x = ∑ k ∈ s, A k x := by
  exact map_sum (ContinuousLinearMap.apply ℝ F x) A s


lemma clm_snd_apply_phase (z : Phase) :
    (ContinuousLinearMap.snd ℝ Pos Pos) z = z.2 := rfl

set_option maxHeartbeats 790000 in

lemma clm_fst_apply_phase (z : Phase) :
    (ContinuousLinearMap.fst ℝ Pos Pos) z = z.1 := rfl


lemma sum_adjugate_mul_A_mul_eq_det_mul_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M A : Matrix ι ι ℝ) :
    (∑ j : ι, ∑ i : ι, M.adjugate j i * (A * M) i j) = M.det * A.trace := by
  classical
  have h1 : ∀ j i : ι,
      M.adjugate j i * (A * M) i j = ∑ k : ι, M.adjugate j i * (A i k * M k j) := by
    intro j i
    rw [Matrix.mul_apply, Finset.mul_sum]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ i : ι,
      (∑ j : ι, ∑ k : ι, M.adjugate j i * (A i k * M k j)) =
        ∑ k : ι, (∑ j : ι, M k j * M.adjugate j i) * A i k := by
    intro i
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h2]
  have h3 : ∀ i : ι,
      (∑ k : ι, (∑ j : ι, M k j * M.adjugate j i) * A i k) =
        ∑ k : ι, (if k = i then M.det else 0) * A i k := by
    intro i
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have h := congrFun (congrFun (Matrix.mul_adjugate M) k) i
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.det] using h
  simp_rw [h3]
  have hsum : ∀ x : ι, (∑ k : ι, (if k = x then M.det else 0) * A x k) = M.det * A x x := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  simp only [hsum, Matrix.trace, Matrix.diag_apply]
  rw [Finset.mul_sum]


lemma det_eq_det_initial_of_trace_zero_Ioo {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J A : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b)
    (hJcont : ∀ i j : ι, ContinuousOn (fun s : ℝ => J s i j) (Set.Icc a b))
    (hJ : ∀ t ∈ Set.Ioo a b, ∀ i j : ι,
      HasDerivAt (fun s : ℝ => J s i j) ((A t * J t) i j) t)
    (htrace : ∀ t ∈ Set.Ioo a b, (A t).trace = 0) :
    ∀ t ∈ Set.Icc a b, (J t).det = (J a).det := by
  have hdet_entry_deriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s : ℝ => (J s).det) 0 t := by
    intro t ht
    have h := RieszChaos.ProofsB.S6.hasDerivAt_det_entries
      (M := J) (M' := A t * J t) (t₀ := t) (hJ t ht)
    have hval : (∑ j : ι, ∑ i : ι, (J t).adjugate j i *
        (A t * J t) i j) = (J t).det * (A t).trace :=
      sum_adjugate_mul_A_mul_eq_det_mul_trace (J t) (A t)
    rw [hval, htrace t ht, mul_zero] at h
    exact h
  have hmatcont : ContinuousOn (fun s : ℝ => J s) (Set.Icc a b) := by
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_matrix fun i j => ?_
    have hc := hJcont i j
    rwa [continuousOn_iff_continuous_restrict] at hc
  have hdetcont_global : Continuous (fun M : Matrix ι ι ℝ => M.det) := by
    simpa using (Continuous.matrix_det (A := fun M : Matrix ι ι ℝ => M) continuous_id)
  intro t ht
  by_cases hat : a = t
  · subst hat; rfl
  · have hlt : a < t := lt_of_le_of_ne ht.1 hat
    have hcont : ContinuousOn (fun s : ℝ => (J s).det) (Set.Icc a t) :=
      hdetcont_global.comp_continuousOn (hmatcont.mono (fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩))
    have hint : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume a t :=
      intervalIntegrable_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun s : ℝ => (J s).det) (f' := fun _ : ℝ => (0 : ℝ)) hlt.le
      hcont (fun s hs => hdet_entry_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩) hint
    simp only [intervalIntegral.integral_zero] at hftc
    linarith


lemma det_eq_one_of_trace_zero_flow_Ioo {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J A : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b)
    (hJ0 : J a = 1)
    (hJcont : ∀ i j : ι, ContinuousOn (fun s : ℝ => J s i j) (Set.Icc a b))
    (hJ : ∀ t ∈ Set.Ioo a b, ∀ i j : ι,
      HasDerivAt (fun s : ℝ => J s i j) ((A t * J t) i j) t)
    (htrace : ∀ t ∈ Set.Ioo a b, (A t).trace = 0) :
    ∀ t ∈ Set.Icc a b, (J t).det = 1 := by
  intro t ht
  rw [det_eq_det_initial_of_trace_zero_Ioo (A := A) hab hJcont hJ htrace t ht, hJ0,
    Matrix.det_one]


lemma det_eq_det_initial_of_trace_zero' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J A : ℝ → Matrix ι ι ℝ} {a b : ℝ}
    (hJ : ∀ t ∈ Set.Icc a b, ∀ i j : ι,
      HasDerivAt (fun s : ℝ => J s i j) ((A t * J t) i j) t)
    (htrace : ∀ t ∈ Set.Icc a b, (A t).trace = 0) :
    ∀ t ∈ Set.Icc a b, (J t).det = (J a).det := by
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s : ℝ => (J s).det) 0 t := by
    intro t ht
    have h := RieszChaos.ProofsB.S6.hasDerivAt_det_entries
      (M := J) (M' := A t * J t) (t₀ := t) (hJ t ht)
    have hval : (∑ j : ι, ∑ i : ι, (J t).adjugate j i *
        (A t * J t) i j) = (J t).det * (A t).trace :=
      sum_adjugate_mul_A_mul_eq_det_mul_trace (J t) (A t)
    rw [hval, htrace t ht, mul_zero] at h
    exact h
  intro t ht
  have hat : a ≤ t := ht.1
  have hcont : ContinuousOn (fun s : ℝ => (J s).det) (Set.Icc a t) := by
    intro s hs
    have hsh : s ∈ Set.Icc a b := ⟨hs.1, le_trans hs.2 ht.2⟩
    exact (hderiv s hsh).differentiableAt.continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume a t :=
    intervalIntegrable_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s : ℝ => (J s).det)
    (f' := fun _ : ℝ => (0 : ℝ)) hat hcont
    (fun s hs =>
      hderiv s ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) ht.2⟩) hint
  simp only [intervalIntegral.integral_zero] at hftc
  linarith


theorem limit_jacobian_det_eq_one_of_force'
    {J : ℝ → Matrix (Sum (Fin 3) (Fin 3)) (Sum (Fin 3) (Fin 3)) ℝ}
    {F : ℝ → Phase → Pos} {γ : ℝ → Phase} {a b : ℝ} (hab : a ≤ b)
    (hJ0 : J a = 1)
    (hFdiv : ∀ t ∈ Set.Icc a b, ∀ p : Phase, divSecond (F t) p = 0)
    (hJ' : ∀ t ∈ Set.Icc a b, ∀ i j : Sum (Fin 3) (Fin 3),
      HasDerivAt (fun s : ℝ => J s i j)
        ((phaseVecFieldMatrix (F t) (γ t) * J t) i j) t) :
    ∀ t ∈ Set.Icc a b, (J t).det = 1 := by
  have htrace : ∀ t ∈ Set.Icc a b, (phaseVecFieldMatrix (F t) (γ t)).trace = 0 := by
    intro t ht
    rw [trace_phaseVecFieldMatrix_eq_divSecond]
    exact hFdiv t ht (γ t)
  have h := det_eq_det_initial_of_trace_zero' (ι := Sum (Fin 3) (Fin 3))
    hJ' htrace
  intro t ht
  rw [h t ht, hJ0, Matrix.det_one]


end RieszChaos
