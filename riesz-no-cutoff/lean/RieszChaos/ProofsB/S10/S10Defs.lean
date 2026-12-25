module

public import RieszChaos.ProofsB.S4.S4GoodDefs
public import RieszChaos.ProofsB.S4.S4Scales
public import RieszChaos.ProofsB.S1.Scale
public import RieszChaos.ProofsB.S3.GoodMeasure
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# S10: prediction variation bound `eq:trpred` and background row `eq:row`

Definitions for job S10 of `harness/PLAN-MICRO.md`, TeX 1612--1685:

* `predictionJKernel`, `predictionJ`: the symmetric matrix `J^l` of
  TeX 1576 (the fixed `C` of the text is normalised to `1`);
* `predictionBStar`, `predictionBStarPow`: the operator `B_l^*` and its
  powers acting on `Fin N → ℝ`;
* `predictionW`: the source vector `W^l` of TeX 1615;
* `newtonAccel`, `predictionDelta`: `𝔞_i` and
  `Δ_i = 𝔞_i - E_s(x_i)` of TeX 372;
* `mathcalT`: the operator `𝒯 = D_N - ∂_u` acting on a time-dependent
  phase-valued function of the initial configuration;
* `predictionVerr`: the propagated background error `V^{err}` of
  TeX 1622;
* `S9JInput`: the two open `eq:J` expectation estimates of S9 (and the
  elementary comparison `J^l ≤ K H^l`, also owned by S9);
* `S5VariationInput`: the open variation estimates of S5 (part (ii)),
  stated for the actual variations of the actual predicted paths.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-! ## Elementary symmetries of `ρ_l`, `B_l`, `M^l` -/

lemma predictionRho_neg (row : ScalesRow) (N : ℕ) (lval : ℝ) (W : Pos) :
    predictionRho row N lval (-W) = predictionRho row N lval W := by
  unfold predictionRho
  rw [norm_neg]

lemma predictionRadius_neg (row : ScalesRow) (N : ℕ) (lval : ℝ) (W : Pos) :
    predictionRadius row N lval (-W) = predictionRadius row N lval W := by
  unfold predictionRadius
  rw [predictionRho_neg]

lemma predictionM_neg (row : ScalesRow) (N : ℕ) (lval : ℝ) (Y W : Pos) :
    predictionM row N lval (-Y) (-W) = predictionM row N lval Y W := by
  simp only [predictionM, predictionRadius, predictionRho, norm_neg]

/-! ## The matrix `J^l` of TeX 1576 -/

/-- The integrand of `J^l_{ik}` of TeX 1576--1578 at offset `u`, for the
independent relative path of `z,z'`. -/
noncomputable def predictionJKernel (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) : ℝ := by
  classical
  exact ∫ u in (0 : ℝ)..(signH row N),
    (u * predictionM row N lval
        (position (independentRel Φ s u z z'))
        (velocity (independentRel Φ s u z z'))
      + (if ‖position (independentRel Φ s u z z')‖ ≤
            3 * predictionRadius row N lval (velocity (independentRel Φ s u z z'))
         then (1 : ℝ) else 0) /
          (predictionRho row N lval (velocity (independentRel Φ s u z z')) *
            predictionRadius row N lval (velocity (independentRel Φ s u z z')) ^
              (2 - (row.d : ℝ))))

/-- `J^l_{ik}` of TeX 1576 (fixed constant normalised to `1`), with the
zero diagonal `J^l_{kk} = 0` required for the symmetric non-negative
matrix of TeX 1574. -/
noncomputable def predictionJ (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N) : ℝ :=
  if i = k then 0 else (1 / (N : ℝ)) * predictionJKernel row N lval Φ s (Z i) (Z k)

/-- The kernel used in the one-particle `eq:J` expectation bounds: the
same integrand as `predictionJ`, set to zero on the diagonal `z' = z`. -/
noncomputable def predictionJKernelOffDiag (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) : ℝ :=
  if z' = z then 0 else predictionJKernel row N lval Φ s z z'

lemma predictionJ_self_eq_zero (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i : Fin N) (Z : Config N) :
    predictionJ row N lval Φ s i i Z = 0 := by
  simp [predictionJ]

lemma predictionJ_nonneg {row : ScalesRow} (_hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N) :
    0 ≤ predictionJ row N lval Φ s i k Z := by
  classical
  have hlpos : 0 < lval := by
    rcases hlval with rfl | rfl
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hHpos : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hNpos : 0 ≤ (1 / (N : ℝ)) := by positivity
  by_cases hik : i = k
  · simp [predictionJ, hik]
  · simp only [predictionJ, ite_eq_right hik]
    unfold predictionJKernel
    refine mul_nonneg hNpos ?_
    refine intervalIntegral.integral_nonneg hHpos ?_
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hBpos : 0 < predictionRadius row N lval (velocity (independentRel Φ s u (Z i) (Z k))) :=
      predictionRadius_pos row hN hlpos _
    have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hlpos
    have hρpos : 0 < predictionRho row N lval (velocity (independentRel Φ s u (Z i) (Z k))) :=
      predictionRho_pos row N lval _ hθpos
    have hM1 : 1 ≤ predictionM row N lval
        (position (independentRel Φ s u (Z i) (Z k)))
        (velocity (independentRel Φ s u (Z i) (Z k))) := by
      unfold predictionM
      have hpow : 0 ≤ (predictionRadius row N lval
          (velocity (independentRel Φ s u (Z i) (Z k))) +
          ‖position (independentRel Φ s u (Z i) (Z k))‖) ^ (-3 + (row.d : ℝ)) :=
        Real.rpow_nonneg (add_nonneg hBpos.le (norm_nonneg _)) _
      linarith
    have h1 : 0 ≤ u * predictionM row N lval
        (position (independentRel Φ s u (Z i) (Z k)))
        (velocity (independentRel Φ s u (Z i) (Z k))) :=
      mul_nonneg hu0 (by linarith)
    have hden : 0 ≤ predictionRho row N lval (velocity (independentRel Φ s u (Z i) (Z k))) *
        predictionRadius row N lval (velocity (independentRel Φ s u (Z i) (Z k))) ^
          (2 - (row.d : ℝ)) :=
      mul_nonneg hρpos.le (Real.rpow_nonneg hBpos.le _)
    have h2 : 0 ≤ (if ‖position (independentRel Φ s u (Z i) (Z k))‖ ≤
              3 * predictionRadius row N lval (velocity (independentRel Φ s u (Z i) (Z k)))
           then (1 : ℝ) else 0) /
            (predictionRho row N lval (velocity (independentRel Φ s u (Z i) (Z k))) *
              predictionRadius row N lval (velocity (independentRel Φ s u (Z i) (Z k))) ^
                (2 - (row.d : ℝ))) := by
      split_ifs
      · exact div_nonneg (by norm_num) hden
      · exact div_nonneg (by norm_num) hden
    exact add_nonneg h1 h2

/-- Symmetry `J^l_{ik} = J^l_{ki}` (including the zero diagonal). -/
lemma predictionJ_comm (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N) :
    predictionJ row N lval Φ s i k Z = predictionJ row N lval Φ s k i Z := by
  classical
  by_cases hik : i = k
  · subst i
    simp [predictionJ]
  · have hki : k ≠ i := Ne.symm hik
    simp only [predictionJ, ite_eq_right hik, ite_eq_right hki]
    have hneg : ∀ u : ℝ, independentRel Φ s u (Z k) (Z i) =
        -independentRel Φ s u (Z i) (Z k) := by
      intro u
      unfold independentRel
      abel
    have hfun : ∀ u : ℝ,
        (u * predictionM row N lval
            (position (independentRel Φ s u (Z i) (Z k)))
            (velocity (independentRel Φ s u (Z i) (Z k)))
          + (if ‖position (independentRel Φ s u (Z i) (Z k))‖ ≤
                3 * predictionRadius row N lval (velocity (independentRel Φ s u (Z i) (Z k)))
             then (1 : ℝ) else 0) /
              (predictionRho row N lval (velocity (independentRel Φ s u (Z i) (Z k))) *
                predictionRadius row N lval (velocity (independentRel Φ s u (Z i) (Z k))) ^
                  (2 - (row.d : ℝ)))) =
        (u * predictionM row N lval
            (position (independentRel Φ s u (Z k) (Z i)))
            (velocity (independentRel Φ s u (Z k) (Z i)))
          + (if ‖position (independentRel Φ s u (Z k) (Z i))‖ ≤
                3 * predictionRadius row N lval (velocity (independentRel Φ s u (Z k) (Z i)))
             then (1 : ℝ) else 0) /
              (predictionRho row N lval (velocity (independentRel Φ s u (Z k) (Z i))) *
                predictionRadius row N lval (velocity (independentRel Φ s u (Z k) (Z i))) ^
                  (2 - (row.d : ℝ)))) := by
      intro u
      rw [hneg u]
      have hp : position (-independentRel Φ s u (Z i) (Z k)) =
          -position (independentRel Φ s u (Z i) (Z k)) := rfl
      have hv : velocity (-independentRel Φ s u (Z i) (Z k)) =
          -velocity (independentRel Φ s u (Z i) (Z k)) := rfl
      rw [hp, hv, predictionM_neg, predictionRho_neg, predictionRadius_neg, norm_neg]
    unfold predictionJKernel
    refine congrArg (fun x : ℝ => (1 / (N : ℝ)) * x) ?_
    apply intervalIntegral.integral_congr
    intro u _
    exact hfun u

/-! ## The operator `B_l^*`, the source `W^l` and the propagated error -/

/-- The matrix `(J^l_{kp})_Z` evaluated at a configuration `Z`. -/
noncomputable def predictionJMatrix (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N) : Fin N → Fin N → ℝ :=
  fun k p => predictionJ row N lval Φ s k p Z

lemma predictionJMatrix_diag (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N) (k : Fin N) :
    predictionJMatrix row N lval Φ s Z k k = 0 :=
  predictionJ_self_eq_zero row N lval Φ s k Z

/-- `(B^* v)_k = ∑_{p ∈ I} J_{kp} (v_k + v_p)` for a symmetric matrix `J`
and an index set `I`.  For the actual zero-diagonal matrix `predictionJMatrix`
the `p = k` term is zero; see `predictionBStar_predictionJMatrix_eq_erase`. -/
def predictionBStar {N : ℕ} (J : Fin N → Fin N → ℝ) (I : Finset (Fin N))
    (v : Fin N → ℝ) : Fin N → ℝ :=
  fun k => ∑ p ∈ I, J k p * (v k + v p)

lemma predictionBStar_eq_erase_of_diag_zero {N : ℕ} (J : Fin N → Fin N → ℝ)
    (I : Finset (Fin N)) (v : Fin N → ℝ) (k : Fin N) (hdiag : J k k = 0) :
    predictionBStar J I v k = ∑ p ∈ I.erase k, J k p * (v k + v p) := by
  unfold predictionBStar
  by_cases hk : k ∈ I
  · rw [← Finset.insert_erase hk, Finset.sum_insert (Finset.notMem_erase k I), hdiag]
    simp
  · rw [Finset.erase_eq_of_notMem hk]

lemma predictionBStar_predictionJMatrix_eq_erase (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N) (I : Finset (Fin N))
    (v : Fin N → ℝ) (k : Fin N) :
    predictionBStar (predictionJMatrix row N lval Φ s Z) I v k =
      ∑ p ∈ I.erase k, predictionJMatrix row N lval Φ s Z k p * (v k + v p) :=
  predictionBStar_eq_erase_of_diag_zero _ I v k
    (predictionJMatrix_diag row N lval Φ s Z k)

/-- Iterates `(B^*)^r` acting on vectors. -/
def predictionBStarPow {N : ℕ} (J : Fin N → Fin N → ℝ) (I : Finset (Fin N)) :
    ℕ → (Fin N → ℝ) → (Fin N → ℝ)
  | 0 => fun v => v
  | r + 1 => fun v => predictionBStar J I (predictionBStarPow J I r v)

/-- The Newton acceleration `𝔞_i = N^{-1} ∑_{j ≠ i} K(x_i - x_j)`. -/
noncomputable def newtonAccel (α : ℝ) (N : ℕ) (Z : Config N) (i : Fin N) : Pos :=
  (1 / (N : ℝ)) • ∑ j ∈ Finset.univ.erase i,
    rieszKernel α (position (Z i) - position (Z j))

/-- The initial acceleration discrepancy `Δ_i = 𝔞_i - E_s(x_i)` of TeX 372. -/
noncomputable def predictionDelta (α : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ) (N : ℕ)
    (Z : Config N) (i : Fin N) : Pos :=
  newtonAccel α N Z i - rieszField α f s (position (Z i))

/-- The source vector `W^l_k` of TeX 1615. -/
noncomputable def predictionW (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (lval : ℝ) (i j k : Fin N) (Z : Config N) : ℝ :=
  (1 / (N : ℝ)) *
    ((∑ p ∈ (predictionIndexSet i j).erase k,
        ‖rieszKernel α (position (Z k) - position (Z p)) -
          predictionQ α χ row N lval
            (position (Z k) - position (Z p))
            (velocity (Z k) - velocity (Z p))‖)
      + ‖rieszKernel α (position (Z k) - position (Z i))‖
      + ‖rieszKernel α (position (Z k) - position (Z j))‖)

/-- The initial source for the tested particle in `eq:trpred`: the
Newton-minus-predicted acceleration row at zero, including the bare force
of `j`. -/
noncomputable def predictionSource (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (i j : Fin N) (Z : Config N) : ℝ :=
  (1 / (N : ℝ)) *
    ((∑ k ∈ predictionIndexSet i j,
        ‖rieszKernel α (position (Z i) - position (Z k)) -
          predictionQ α χ row N (signB row N)
            (position (Z i) - position (Z k))
            (velocity (Z i) - velocity (Z k))‖)
      + ‖rieszKernel α (position (Z i) - position (Z j))‖)

/-- The propagated background error `V^{err}` of TeX 1622:
`W^{b'} + B_1^* ∑_{r=0}^{n-2} (B_0^*)^r W^b
 + C B_1^* (B_0^*)^{n-1} |Δ|`. -/
noncomputable def predictionVerr (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (Cdelta : ℝ) : Fin N → ℝ :=
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ := fun k p => predictionJ row N (signB row N) Φ s k p Z
  let J1 : Fin N → Fin N → ℝ := fun k p => predictionJ row N (signBPrime row N) Φ s k p Z
  let Wb : Fin N → ℝ := fun k => predictionW α χ row N (signB row N) i j k Z
  let Wbp : Fin N → ℝ := fun k => predictionW α χ row N (signBPrime row N) i j k Z
  let Δ : Fin N → ℝ := fun k => ‖predictionDelta α f s N Z k‖
  fun k => Wbp k
    + predictionBStar J1 I
        (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k
    + Cdelta * predictionBStar J1 I
        (predictionBStarPow J0 I (n - 1) Δ) k

/-- Row sum of a matrix on `I`. -/
def predictionRowSum {N : ℕ} (J : Fin N → Fin N → ℝ) (I : Finset (Fin N))
    (i : Fin N) : ℝ :=
  ∑ k ∈ I, J i k

/-! ## The operator `𝒯 = D_N - ∂_u` on predicted paths -/

/-- The Newton generator `D_N` acting on a phase-valued function of the
initial configuration: differentiation in each initial mark along the
Newton vector field `(v_k, 𝔞_k)`. -/
noncomputable def phaseNewtonGenerator (α : ℝ) (N : ℕ) (Z : Config N)
    (F : Config N → Phase) : Phase :=
  ∑ k : Fin N,
    fderiv ℝ (fun z : Phase => F (Function.update Z k z)) (Z k)
      (velocity (Z k), newtonAccel α N Z k)

/-- `𝒯 = D_N - ∂_u` on a time-dependent phase-valued function of the
initial configuration, at offset `u`. -/
noncomputable def mathcalT (α : ℝ) (N : ℕ) (u : ℝ) (Z : Config N)
    (F : ℝ → Config N → Phase) : Phase :=
  phaseNewtonGenerator α N Z (fun Z' => F u Z') - deriv (fun r => F r Z) u

/-- The scalar quantity `|𝒯V| + |𝒯X|/u` (with `u = 0` handled by `x/0 = 0`). -/
noncomputable def variationSize (w : Phase) (u : ℝ) : ℝ :=
  ‖velocity w‖ + ‖position w‖ / u

/-- Variation of a background iterate `backgroundPath ... t k` under `𝒯`. -/
noncomputable def backgroundVariation (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N)
    (t : ℕ) (k : Fin N) (u : ℝ) (Z : Config N) : Phase :=
  mathcalT α N u Z (fun r Z' => backgroundPath α χ row Φ n s N i j t k r Z')

/-- Variation of a tested iterate `testedPath ... start t` under `𝒯`. -/
noncomputable def testedVariation (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N)
    (t : ℕ) (u : ℝ) (Z : Config N) : Phase :=
  mathcalT α N u Z (fun r Z' => testedPath α χ row Φ n s N i j start t r Z')

/-! ## Explicit open inputs: S9 (`eq:J`) and S5 (variation equations) -/

/-- The exact open inputs of S9 used by S10: `l ≤ h`, the comparison
`J^l ≲ H^l` (TeX 1579--1585), and the two `eq:J` expectation estimates
(TeX 1588--1590), with arbitrary `N^η` losses as in `≲_*`. -/
structure S9JInput (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (flow : IndependentVlasovFlow α T f) (s : ℝ) : Prop where
  le_H : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (row : ScalesRow), IsSignScaleRow row → ∀ (N : ℕ), 1 ≤ N →
      ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ i k : Fin N, ∀ Z : Config N,
        predictionJ row N lval flow.Φ s i k Z ≤
          K * predictionH row N lval flow.Φ s i k Z
  eqJ_first : ∀ (row : ScalesRow), IsSignScaleRow row → ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval → ∀ z : Phase,
        (∫ z' : Phase, predictionJKernelOffDiag row N lval flow.Φ s z z'
            ∂(vlasovMeasure f s)) ≤
          C * (N : ℝ) ^ η * (signH row N) ^ 2
  eqJ_weighted : ∀ (row : ScalesRow), IsSignScaleRow row → ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval → ∀ z : Phase, ∀ ζ : Pos,
        (∫ z' : Phase, predictionJKernelOffDiag row N lval flow.Φ s z z' *
            ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)) ≤
          C * (N : ℝ) ^ η

/-- The exact open S5 variation input (part (ii), TeX 1566--1585).  It
states the one-step contraction/forcing recurrence for the actual `𝒯`
variations of the actual predicted paths; `C0, C0'` are the constants of
the independent-path bound `|𝒯V|+|𝒯X|/u ≤ C|Δ|`. -/
structure S5VariationInput (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (Z : Config N) (C0 C0' : ℝ) where
  delta : ℕ → Fin N → ℝ
  tau : ℕ → ℝ
  delta_nonneg : ∀ t k, k ∈ predictionIndexSet i j → 0 ≤ delta t k
  tau_nonneg : ∀ t, 0 ≤ tau t
  delta_bounds : ∀ t k, k ∈ predictionIndexSet i j →
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (backgroundVariation α χ row flow.Φ n s N i j t k u Z) u ≤
        delta t k
  tau_bounds : ∀ t, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariation α χ row flow.Φ n s N i j i t u Z) u ≤ tau t
  delta_zero : ∀ k ∈ predictionIndexSet i j,
    delta 0 k ≤ C0 * ‖predictionDelta α f s N Z k‖
  delta_coarse : ∀ t < n - 1, ∀ k ∈ predictionIndexSet i j,
    delta (t + 1) k ≤
      predictionW α χ row N (signB row N) i j k Z +
        predictionBStar
          (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
          (predictionIndexSet i j) (delta t) k
  delta_final : ∀ k ∈ predictionIndexSet i j,
    delta n k ≤
      predictionW α χ row N (signBPrime row N) i j k Z +
        predictionBStar
          (fun k p => predictionJ row N (signBPrime row N) flow.Φ s k p Z)
          (predictionIndexSet i j) (delta (n - 1)) k
  tau_zero : tau 0 ≤ C0' * ‖predictionDelta α f s N Z i‖
  tau_step : ∀ t < n,
    tau (t + 1) ≤ predictionSource α χ row N i j Z +
      (∑ k ∈ predictionIndexSet i j,
        predictionJ row N (signB row N) flow.Φ s i k Z * delta n k) +
      (predictionRowSum
        (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
        (predictionIndexSet i j) i) * tau t

end RieszChaos.ProofsB.S10
