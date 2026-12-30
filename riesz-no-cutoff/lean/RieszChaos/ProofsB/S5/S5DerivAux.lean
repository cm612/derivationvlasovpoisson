module

public import RieszChaos.ProofsB.S5.S5Induction
public import RieszChaos.ProofsB.S5.S5Majorant
public import RieszChaos.ProofsB.S4.S4Scales
public import RieszChaos.ProofsB.S5.S5DerivOneStep
public import RieszChaos.ProofsB.S5.S5DetCore

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-- `freeScaled` as a continuous linear map. -/
noncomputable def freeScaledCLM (h r : ℝ) : Phase →L[ℝ] Phase :=
  ((ContinuousLinearMap.fst ℝ Pos Pos) +
      (r / h) • (ContinuousLinearMap.snd ℝ Pos Pos)).prod
    (ContinuousLinearMap.snd ℝ Pos Pos)

lemma freeScaledCLM_apply (h r : ℝ) (z : Phase) :
    freeScaledCLM h r z = freeScaled h r z := by
  simp [freeScaledCLM, freeScaled, position, velocity]

lemma contDiff_freeScaled (h r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (freeScaled h r) := by
  have hfun : freeScaled h r = ⇑(freeScaledCLM h r) := by
    funext z; exact (freeScaledCLM_apply h r z).symm
  rw [hfun]
  exact ContinuousLinearMap.contDiff _

lemma norm_freeScaledCLM_le_two {h r : ℝ} (hh : 0 < h) (hr0 : 0 ≤ r) (hrh : r ≤ h) :
    ‖freeScaledCLM h r‖ ≤ 2 := by
  have hfst : ‖ContinuousLinearMap.fst ℝ Pos Pos‖ ≤ 1 :=
    ContinuousLinearMap.norm_fst_le (𝕜 := ℝ) (E := Pos) (F := Pos)
  have hsnd : ‖ContinuousLinearMap.snd ℝ Pos Pos‖ ≤ 1 :=
    ContinuousLinearMap.norm_snd_le (𝕜 := ℝ) (E := Pos) (F := Pos)
  have hc : |r / h| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hr0 hh.le)]
    exact (div_le_one hh).mpr hrh
  have hfirst : ‖(ContinuousLinearMap.fst ℝ Pos Pos) +
      (r / h) • (ContinuousLinearMap.snd ℝ Pos Pos)‖ ≤ 2 := by
    have h2 : ‖(r / h) • (ContinuousLinearMap.snd ℝ Pos Pos)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [abs_nonneg (r / h), hsnd, hc]
    calc ‖(ContinuousLinearMap.fst ℝ Pos Pos) +
          (r / h) • (ContinuousLinearMap.snd ℝ Pos Pos)‖
        ≤ ‖(ContinuousLinearMap.fst ℝ Pos Pos)‖ +
            ‖(r / h) • (ContinuousLinearMap.snd ℝ Pos Pos)‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have hprod := ContinuousLinearMap.opNorm_prod
    ((ContinuousLinearMap.fst ℝ Pos Pos) +
      (r / h) • (ContinuousLinearMap.snd ℝ Pos Pos))
    (ContinuousLinearMap.snd ℝ Pos Pos)
  rw [freeScaledCLM, hprod, Prod.norm_def]
  exact max_le hfirst (by linarith [hsnd])

/-- Iterated derivatives of a continuous linear map vanish from order two on. -/
lemma iteratedFDeriv_clm_eq_zero_of_two_le (L : Phase →L[ℝ] Phase) :
    ∀ k : ℕ, 2 ≤ k → iteratedFDeriv ℝ k (⇑L) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | _ | k
    · omega
    · omega
    · funext z
      rw [iteratedFDeriv_succ_eq_comp_left]
      simp only [Function.comp_apply, Pi.zero_apply]
      cases k with
      | zero =>
          have h1 : iteratedFDeriv ℝ 1 (⇑L) =
              Function.const Phase (iteratedFDeriv ℝ 1 (⇑L) 0) := by
            funext y
            apply ContinuousMultilinearMap.ext
            intro m
            simp only [Function.const_apply, iteratedFDeriv_one_apply]
            simp
          have hz : fderiv ℝ (iteratedFDeriv ℝ 1 (⇑L)) = 0 := by
            rw [h1, fderiv_const]
          rw [hz]
          rfl
      | succ k' =>
          have hprev := ih (k' + 2) (by omega) (by omega)
          have hprev' : iteratedFDeriv ℝ (k' + 1 + 1) (⇑L) = 0 := by
            simpa using hprev
          have hz : fderiv ℝ (iteratedFDeriv ℝ (k' + 1 + 1) (⇑L)) = 0 := by
            rw [hprev', fderiv_zero]
          rw [hz]
          rfl

lemma norm_iteratedFDeriv_freeScaled {h r : ℝ} (hh : 0 < h) (hr0 : 0 ≤ r) (hrh : r ≤ h) :
    ∀ (m : ℕ), 1 ≤ m → ∀ z : Phase,
      ‖iteratedFDeriv ℝ m (freeScaled h r) z‖ ≤ (if m = 1 then 2 else 0) := by
  intro m hm z
  have hfun : freeScaled h r = ⇑(freeScaledCLM h r) := by
    funext y; exact (freeScaledCLM_apply h r y).symm
  rw [hfun]
  by_cases hm1 : m = 1
  · subst hm1
    simp only [ite_true, norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
    exact norm_freeScaledCLM_le_two hh hr0 hrh
  · have hm2 : 2 ≤ m := by omega
    simp only [hm1, ite_false]
    rw [iteratedFDeriv_clm_eq_zero_of_two_le (freeScaledCLM h r) m hm2]
    simp

/-- The unscaled path of one particle after one integrated update with a finite
sum of regularised forces along previous path `γ` and fixed backgrounds `B`. -/
noncomputable def sumUpdatePath {ι : Type*} (S : Finset ι) (α : ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) (γ : ℝ → Phase → Phase)
    (B : ι → ℝ → Phase) (z0 : Phase) (u : ℝ) : Phase :=
  integralUpdate
    (fun r : ℝ => ∑ k ∈ S, ((N : ℝ)⁻¹) • predictionQ α χ row N lval
      (position (γ r z0 - B k r)) (velocity (γ r z0 - B k r))) z0 u

lemma scaledPath_sumUpdatePath {ι : Type*} (S : Finset ι) (α : ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) (γ : ℝ → Phase → Phase)
    (B : ι → ℝ → Phase) {b h u : ℝ} (hb : b ≠ 0) (hh : h ≠ 0) (hu0 : 0 ≤ u)
    (z : Phase) (w₂ : ι → Phase)
    (hQcont : ∀ k ∈ S, ContinuousOn
      (fun r : ℝ => predictionQ α χ row N lval
        (position (γ r (unscalePhase b h z) - B k r))
        (velocity (γ r (unscalePhase b h z) - B k r)))
      (Set.Icc (0 : ℝ) u)) :
    scaledPath b h (fun r z0 => sumUpdatePath S α χ row N lval γ B z0 r) u z =
      freeScaled h u z +
        ∑ k ∈ S, scaledSummandUpdate α χ row N lval b h γ (fun r _ => B k r) u
          (z, w₂ k) := by
  unfold scaledPath
  have hz : scalePhase b h (unscalePhase b h z) = z := scalePhase_unscalePhase hb hh z
  have h := scalePhase_integralUpdate_eq_free_add_sum S γ B (unscalePhase b h z) w₂
    hu0 hb hh hQcont
  simpa [sumUpdatePath, hz] using h

/-- Constant phase path families satisfy `ScaledPathDerivInput` with vanishing
derivative constants. -/
noncomputable def scaledPathDerivInput_const (B : ℝ → Phase) (b h lval : ℝ) (j : ℕ) :
    ScaledPathDerivInput b h lval (fun r _ => B r) j where
  D := fun _ => 0
  D_nonneg := fun _ => le_rfl
  contDiff := by
    intro r hr
    have hconst : scaledPath b h (fun r _ => B r) r =
        fun _ : Phase => scalePhase b h (B r) := by
      funext z
      simp [scaledPath]
    rw [hconst]
    exact contDiff_const
  deriv := by
    intro r hr m hm1 hmj z
    have hconst : scaledPath b h (fun r _ => B r) r =
        fun _ : Phase => scalePhase b h (B r) := by
      funext z
      simp [scaledPath]
    rw [hconst, iteratedFDeriv_const_of_ne (n := m) (by omega)]
    simp

/-- Restrict a scaled force derivative input of order `j` to order `m ≤ j`. -/
noncomputable def forceDerivRestrict {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ}
    {lval : ℝ} {j : ℕ} (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    {m : ℕ} (hm : m ≤ j) : PredictionScaledForceDerivInput α χ row N lval m where
  C := hQ.C
  C_nonneg := hQ.C_nonneg
  deriv := fun k hk1 hkm => hQ.deriv k hk1 (le_trans hkm hm)

/-- Restrict a scaled path derivative input of order `j` to order `m ≤ j`. -/
noncomputable def pathDerivRestrict {b h lval : ℝ} {γ : ℝ → Phase → Phase} {j : ℕ}
    (hγ : ScaledPathDerivInput b h lval γ j) {m : ℕ} (hm : m ≤ j) :
    ScaledPathDerivInput b h lval γ m where
  D := hγ.D
  D_nonneg := hγ.D_nonneg
  contDiff := fun r hr => (hγ.contDiff r hr).of_le (by exact_mod_cast hm)
  deriv := fun r hr k hk1 hkm => hγ.deriv r hr k hk1 (le_trans hkm hm)

/-- Tested-step cost absorption `C_j (b'/b)^{j-1} D^j ≤ C_j D` with
`D = N^{a_1+2κ}` (the scale arithmetic of `eq:close`). -/
lemma tested_cost_absorption (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {j : ℕ} (hj : 1 ≤ j) {Cj : ℝ} (hCj : 0 ≤ Cj) :
    Cj * (signBPrime row N / signB row N) ^ (j - 1) *
        ((N : ℝ) ^ (predictionA1 row + 2 * predictionKappa)) ^ j ≤
      Cj * (N : ℝ) ^ (predictionA1 row + 2 * predictionKappa) := by
  have h := deriv_weight_absorption_fine row hrow hN hj
  have h' := mul_le_mul_of_nonneg_left h hCj
  simpa [mul_assoc] using h'

/-- The contraction product `D N^{-a_0+κ}` with `D = N^{a_1+2κ}` equals
`N^{-(a_0-a_1-3κ)}`. -/
lemma contraction_factor_eq (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (predictionA1 row + 2 * predictionKappa) *
        (N : ℝ) ^ (-predictionA0 row + predictionKappa) =
      (N : ℝ) ^ (-(predictionA0 row - predictionA1 row - 3 * predictionKappa)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  rw [← Real.rpow_add hNpos]
  congr 1
  ring

/-- The path family obtained from `testedPath` by varying the initial phase of
`start` and keeping the other initial phases fixed at `Z`. -/
noncomputable def testedFamily (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N)
    (Z : Config N) (t : ℕ) (r : ℝ) (z : Phase) : Phase :=
  testedPath α χ row Φ n s N i j start t r (Function.update Z start z)

lemma testedFamily_zero (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N)
    (Z : Config N) (r : ℝ) (z : Phase) :
    testedFamily α χ row Φ n s N i j start Z 0 r z =
      independentPath Φ s r z := by
  simp [testedFamily, testedPath]

lemma testedFamily_succ (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N)
    (Z : Config N) {t : ℕ} (hstart : start = i ∨ start = j) :
    testedFamily α χ row Φ n s N i j start Z (t + 1) =
      fun r z0 => sumUpdatePath (predictionIndexSet i j) α χ row N (signB row N)
        (testedFamily α χ row Φ n s N i j start Z t)
        (fun k q => backgroundPath α χ row Φ n s N i j n k q Z) z0 r := by
  funext r z0
  have hI : ∀ k ∈ predictionIndexSet i j,
      Function.update Z start z0 k = Z k := by
    intro k hk
    have hkne : k ≠ start := by
      intro h
      rcases hstart with rfl | rfl
      · exact (mem_predictionIndexSet.mp hk).1 h
      · exact (mem_predictionIndexSet.mp hk).2 h
    simp [Function.update, hkne]
  have hrhs : (fun q : ℝ => ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
        predictionQ α χ row N (signB row N)
          (position (testedPath α χ row Φ n s N i j start t q
              (Function.update Z start z0) -
            backgroundPath α χ row Φ n s N i j n k q (Function.update Z start z0)))
          (velocity (testedPath α χ row Φ n s N i j start t q
              (Function.update Z start z0) -
            backgroundPath α χ row Φ n s N i j n k q (Function.update Z start z0)))) =
      fun q : ℝ => ∑ k ∈ predictionIndexSet i j, ((N : ℝ)⁻¹) •
        predictionQ α χ row N (signB row N)
          (position (testedFamily α χ row Φ n s N i j start Z t q z0 -
            backgroundPath α χ row Φ n s N i j n k q Z))
          (velocity (testedFamily α χ row Φ n s N i j start Z t q z0 -
            backgroundPath α χ row Φ n s N i j n k q Z)) := by
    funext q
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hbg := backgroundPath_eq_of_agree (α := α) (Φ := Φ) (n := n) (s := s)
      (N := N) (i := i) (j := j) χ row hI n k hk q
    simp only [testedFamily, hbg]
  -- rewrite the tested successor
  have hsucc := testedPath_succ_eq α χ row Φ n s N i j start t r
    (Function.update Z start z0)
  -- unfold both sides
  simp only [testedFamily, sumUpdatePath]
  rw [hsucc]
  rw [show Function.update Z start z0 start = z0 by simp]
  apply integralUpdate_congr (by simp)
  intro q
  have hbg := fun k (hk : k ∈ predictionIndexSet i j) =>
    backgroundPath_eq_of_agree (α := α) (Φ := Φ) (n := n) (s := s)
      (N := N) (i := i) (j := j) χ row hI n k hk q
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hbg k hk]


/-- If the linearised flow starts at the identity and has zero trace, its
Jacobian determinant is identically one. -/
theorem det_eq_one_of_trace_zero_flow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J A : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b)
    (hJ0 : J a = 1)
    (hJ : ∀ t ∈ Set.Icc a b, ∀ i j : ι,
      HasDerivAt (fun s : ℝ => J s i j) ((A t * J t) i j) t)
    (hdet : ∀ t ∈ Set.Icc a b, (J t).det ≠ 0)
    (htrace : ∀ t ∈ Set.Icc a b, (A t).trace = 0) :
    ∀ t ∈ Set.Icc a b, (J t).det = 1 := by
  have h := det_eq_det_initial_of_trace_zero hab hJ hdet htrace
  intro t ht
  rw [h t ht, hJ0, Matrix.det_one]

/-- Limit one-particle determinant is one when the acceleration field has
vanishing velocity divergence (in particular for the shifted finite sum of
`predictionQ`, by `divSecond_sum_const_mul_predictionQ_zero`). -/
theorem limit_jacobian_det_eq_one_of_force
    {J : ℝ → Matrix (Sum (Fin 3) (Fin 3)) (Sum (Fin 3) (Fin 3)) ℝ}
    {F : ℝ → Phase → Pos} {γ : ℝ → Phase} {a b : ℝ} (hab : a ≤ b)
    (hJ0 : J a = 1)
    (hFdiv : ∀ t ∈ Set.Icc a b, ∀ p : Phase, divSecond (F t) p = 0)
    (hJ' : ∀ t ∈ Set.Icc a b, ∀ i j : Sum (Fin 3) (Fin 3),
      HasDerivAt (fun s : ℝ => J s i j)
        ((phaseVecFieldMatrix (F t) (γ t) * J t) i j) t)
    (hdet : ∀ t ∈ Set.Icc a b, (J t).det ≠ 0) :
    ∀ t ∈ Set.Icc a b, (J t).det = 1 := by
  have htrace : ∀ t ∈ Set.Icc a b, (phaseVecFieldMatrix (F t) (γ t)).trace = 0 := by
    intro t ht
    rw [trace_phaseVecFieldMatrix_eq_divSecond]
    exact hFdiv t ht (γ t)
  exact det_eq_one_of_trace_zero_flow (ι := Sum (Fin 3) (Fin 3))
    hab hJ0 hJ' hdet htrace

/-- Discrete-to-limit determinant error: if `J` is within entrywise
`(C_0 N^{-δ})^n` of a matrix `J_∞` with determinant one and entries bounded
by `X`, and `n δ > 1000`, then `det J = 1 + O(N^{-1000})` with an explicit
constant. -/
theorem one_particle_det_one_add_le_inv_pow {d : ℕ}
    (J Jlim : Matrix (Fin d) (Fin d) ℝ) {X C0 δ : ℝ} {N : ℝ} {n : ℕ}
    (hX : 1 ≤ X) (hC0 : 0 ≤ C0) (hN : 1 ≤ N) (hδ : 0 < δ)
    (hJlim : ∀ i j : Fin d, |Jlim i j| ≤ X)
    (hJlim_det : Jlim.det = 1)
    (hclose : ∀ i j : Fin d, |(J - Jlim) i j| ≤ (C0 * N ^ (-δ)) ^ n)
    (hy1 : (C0 * N ^ (-δ)) ^ n ≤ 1)
    (hn : 1000 < (n : ℝ) * δ) :
    |J.det - 1| ≤
      (d : ℝ) * (Nat.factorial d : ℝ) * (2 * X) ^ (d - 1) *
        (C0 ^ n * N ^ (-1000 : ℝ)) := by
  have hXpos : 0 ≤ X := le_trans zero_le_one hX
  have hC0N : 0 ≤ C0 * N ^ (-δ) := by
    have hNpos : 0 ≤ N := le_trans zero_le_one hN
    positivity
  have hy0 : 0 ≤ (C0 * N ^ (-δ)) ^ n := pow_nonneg hC0N n
  have hpert := abs_det_add_sub_det_le Jlim (J - Jlim) hX hy0 hy1 hJlim hclose
  have hsum : Jlim + (J - Jlim) = J := by abel
  rw [hsum, hJlim_det] at hpert
  refine hpert.trans ?_
  have hpow := contraction_power_le_inv_pow (C := C0) (δ := δ) hC0 hN hδ hn
  have hconst_nonneg : 0 ≤ (d : ℝ) * (Nat.factorial d : ℝ) * (2 * X) ^ (d - 1) := by
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have : (0 : ℝ) ≤ (Nat.factorial d : ℝ) := Nat.cast_nonneg _
    positivity
  exact mul_le_mul_of_nonneg_left hpow hconst_nonneg

end RieszChaos
