module

public import RieszChaos.ProofsB.CutTransport.FinB1
public import RieszChaos.ProofsB.Cut.SwcSgcCloseness
public import RieszChaos.ProofsB.Cut.PathTrial
public import RieszChaos.ProofsB.S11.GoodComplement.Crude4
public import RieszChaos.ProofsB.S5.S5Independent
public import RieszChaos.ProofsB.S4.S4Scales
public import RieszChaos.ProofsB.S4.S4Aux
public import RieszChaos.ProofsB.S4.S4GoodDefs
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom03

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.GfsSplit

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.CutAssembly
open RieszChaos.ProofsB.CutBIII

/-! ## Part FB, step B2a: deterministic estimates on the predicted paths -/

/-- The phase norm (maximum norm) is bounded by the Japanese bracket. -/
lemma fib_norm_le_jb (z : Phase) : ‖z‖ ≤ japaneseBracket z := by
  rw [Prod.norm_def]
  apply max_le
  · have h1 : ‖z.1‖ = Real.sqrt (‖z.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    unfold japaneseBracket
    rw [h1]
    apply Real.sqrt_le_sqrt
    unfold phaseNormSq
    nlinarith [sq_nonneg ‖z.2‖]
  · have h1 : ‖z.2‖ = Real.sqrt (‖z.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    unfold japaneseBracket
    rw [h1]
    apply Real.sqrt_le_sqrt
    unfold phaseNormSq
    nlinarith [sq_nonneg ‖z.1‖]

/-- The numerical exponent: `(signB/signH) * predictionTarget 0 ≤ 1` on both rows. -/
lemma fib_BQ_le_one (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    signB row N / signH row N * predictionTarget row N 0 ≤ 1 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have he : -(row.b : ℝ) - -(row.h : ℝ) + (-predictionA0 row + predictionKappa) ≤ 0 := by
    rcases hrow with rfl | rfl <;>
      norm_num [predictionA0, predictionKappa, scalesRowSubcritical, scalesRowCoulomb]
  have key : signB row N / signH row N * predictionTarget row N 0 =
      (N : ℝ) ^ (-(row.b : ℝ) - -(row.h : ℝ) + (-predictionA0 row + predictionKappa)) := by
    unfold signB signH lengthScale predictionTarget
    rw [if_pos rfl, ← Real.rpow_sub hN0, ← Real.rpow_add hN0]
  rw [key]
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 he

/-- Scaled-phase norm control: `‖scalePhase b h w‖ ≤ e` gives `‖w‖ ≤ (b/h) e` when `h ≤ 1`. -/
lemma fib_scale_norm_le (b h e : ℝ) (hb : 0 < b) (hh : 0 < h) (hh1 : h ≤ 1) (w : Phase)
    (hw : ‖scalePhase b h w‖ ≤ e) : ‖w‖ ≤ b / h * e := by
  have he : 0 ≤ e := le_trans (norm_nonneg _) hw
  unfold scalePhase at hw
  rw [Prod.norm_def] at hw
  have h1 : ‖b⁻¹ • w.1‖ ≤ e := le_trans (le_max_left _ _) hw
  have h2 : ‖(h / b) • w.2‖ ≤ e := le_trans (le_max_right _ _) hw
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)] at h1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hh hb)] at h2
  have hb1 : ‖w.1‖ ≤ b * e := by
    have : ‖w.1‖ = b * (b⁻¹ * ‖w.1‖) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h1 hb.le
  have hb2 : ‖w.2‖ ≤ b / h * e := by
    have : ‖w.2‖ = b / h * ((h / b) * ‖w.2‖) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h2 (div_pos hb hh).le
  have hbh : b ≤ b / h := by
    rw [le_div_iff₀ hh]
    nlinarith
  have hbe : b * e ≤ b / h * e := mul_le_mul_of_nonneg_right hbh he
  rw [Prod.norm_def]
  exact max_le (hb1.trans hbe) hb2

/-- Growth of the independent path: `‖Φ_{s+u,s} z‖ ≤ 2‖z‖ + CE` for `u ∈ [0,1]`. -/
lemma fib_indep_norm (D : CutTrial) (hBase : BaseProfile D.α D.T D.g) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) D.T) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (z : Phase) :
    ‖independentPath D.flow.Φ s u z‖ ≤ 2 * ‖z‖ + profileFieldBound hBase := by
  have hCE := profileFieldBound_nonneg hBase
  have hv := norm_velocity_independentPath_le D.hα hBase D.flow.characteristic hs hu0 hu1 z
  have hx : ‖position (independentPath D.flow.Φ s u z)‖ ≤
      ‖position z‖ + (‖velocity z‖ + profileFieldBound hBase) := by
    rw [RieszChaos.independentPath_position_eq_integral D.flow.characteristic hs D.hT.le hu0 hu1 z]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := u) (C := ‖velocity z‖ + profileFieldBound hBase)
      (f := fun r => velocity (independentPath D.flow.Φ s r z))
      (fun r hr => by
        rw [Set.uIoc_of_le hu0] at hr
        exact norm_velocity_independentPath_le D.hα hBase D.flow.characteristic hs
          hr.1.le (le_trans hr.2 hu1) z)
    have hlen : |u - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg hu0]; exact hu1
    calc ‖position z + ∫ r in (0 : ℝ)..u, velocity (independentPath D.flow.Φ s r z)‖
        ≤ ‖position z‖ + ‖∫ r in (0 : ℝ)..u, velocity (independentPath D.flow.Φ s r z)‖ :=
          norm_add_le _ _
      _ ≤ ‖position z‖ + (‖velocity z‖ + profileFieldBound hBase) * |u - 0| := by
          linarith
      _ ≤ ‖position z‖ + (‖velocity z‖ + profileFieldBound hBase) := by
          have hnn : 0 ≤ ‖velocity z‖ + profileFieldBound hBase := by positivity
          nlinarith
  have hzx : ‖position z‖ ≤ ‖z‖ := norm_fst_le z
  have hzv : ‖velocity z‖ ≤ ‖z‖ := norm_snd_le z
  rw [Prod.norm_def]
  apply max_le
  · have hx' : ‖(independentPath D.flow.Φ s u z).1‖ ≤ ‖z.1‖ + (‖z.2‖ + profileFieldBound hBase) := hx
    have hz1 : ‖z.1‖ ≤ ‖z‖ := hzx
    have hz2' : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
    linarith [norm_nonneg z]
  · have hv' : ‖(independentPath D.flow.Φ s u z).2‖ ≤ ‖z.2‖ + profileFieldBound hBase := hv
    have hz2 : ‖z.2‖ ≤ ‖z‖ := hzv
    linarith [norm_nonneg z]

/-- The predicted path of a particle of the pair is the tested path at the final iterate
(for `i ≠ j` and `k ∈ {i,j}`). -/
lemma fib_predictedPath_eq (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase)
    (n : ℕ) (s : ℝ) {N : ℕ} {i j k : Fin N} (hij : i ≠ j) (hk : k = i ∨ k = j) (u : ℝ)
    (Z : Config N) :
    predictedPath α χ row Φ n s N i j k u Z = testedPath α χ row Φ n s N i j k n u Z := by
  unfold predictedPath
  rw [dif_pos hij]
  rcases hk with rfl | rfl
  · rw [dif_pos rfl]
  · rw [dif_neg hij.symm, dif_pos rfl]

/-- Pointwise deviation of the predicted paths from the independent paths on the good
event: `‖predictedPath k u Z‖ ≤ 2‖Z k‖ + CE + 2` for `k ∈ {i,j}`, eventually in `N`. -/
lemma fib_pred_dev (D : CutTrial) (hBase : BaseProfile D.α D.T D.g) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N), ∀ Z : Config N,
        PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z →
        ∀ k : Fin N, (k = i ∨ k = j) →
          ‖predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u Z‖ ≤
            2 * ‖Z k‖ + profileFieldBound hBase + 2 := by
  filter_upwards [cut_swc_sgc_all_closeness_row D.flow D.hα (cut_path_trial D) D.hχ D.hrow D.hd,
    eventually_ge_atTop (1 : ℕ)] with N hcl hN
  intro s hs i j hij u hu Z hgood k hk
  have hH1 : signH D.row N ≤ 1 := signH_le_one'' D.row D.hrow hN
  have hu1 : u ≤ 1 := le_trans hu.2 hH1
  have hI := fib_indep_norm D hBase hs hu.1 hu1 (Z k)
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · -- zero iterations: the predicted path is the independent path
    subst hn0
    have hP : predictedPath D.α D.χ D.row D.flow.Φ 0 s N i j k u Z =
        independentPath D.flow.Φ s u (Z k) := by
      rw [fib_predictedPath_eq D.α D.χ D.row D.flow.Φ 0 s hij hk u Z]
      rfl
    rw [hP]
    linarith [norm_nonneg (Z k)]
  · have hc := hcl s hs n hnpos i j Z hij hgood
    dsimp only at hc
    have hk' := (hc.1 k hk n le_rfl).1 u hu
    have hPk := fib_predictedPath_eq D.α D.χ D.row D.flow.Φ n s hij hk u Z
    rw [hPk]
    have hb : 0 < signBPrime D.row N := signBPrime_pos' D.row hN
    have hh : 0 < signH D.row N := signH_pos'' D.row hN
    have hdev := fib_scale_norm_le (signBPrime D.row N) (signH D.row N)
      (2 * (signB D.row N / signBPrime D.row N) * predictionTarget D.row N 0) hb hh hH1 _ hk'
    have hkey : signBPrime D.row N / signH D.row N *
        (2 * (signB D.row N / signBPrime D.row N) * predictionTarget D.row N 0) =
        2 * (signB D.row N / signH D.row N * predictionTarget D.row N 0) := by
      field_simp
    have hq := fib_BQ_le_one D.row D.hrow hN
    have hsub := norm_sub_norm_le (testedPath D.α D.χ D.row D.flow.Φ n s N i j k n u Z)
      (independentPath D.flow.Φ s u (Z k))
    rw [hkey] at hdev
    linarith

end RieszChaos.ProofsB.GfsSplit
