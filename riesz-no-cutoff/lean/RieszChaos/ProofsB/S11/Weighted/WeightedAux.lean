module

public import RieszChaos.ProofsB.S11.Weighted.WeightedLintegral

/-!
# S11 force-weighted estimate: summability and ofReal lintegral bounds
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7

lemma summable_weighted_double_sum
    {d a L u β : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
    (ha : 0 < a) (hL : 0 < L) (hL1 : L < 1) (hu : 0 < u) (hu1 : u < 1)
    (hβ0 : 0 < β) :
    Summable (fun m : ℕ =>
      (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-β) *
        (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q)) := by
  classical
  set S : ℕ → ℝ := fun m => ∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q
    with hS
  set rv : ℕ → ℝ := fun m => (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-β) with hrv
  set r : ℕ → ℝ := fun m => L * (1 / 2 : ℝ) ^ m with hr
  have hrpos : ∀ m, 0 < r m := fun m => by
    dsimp only [r]
    exact mul_pos hL (pow_pos (by norm_num) m)
  have hrlt1 : ∀ m, r m < 1 := by
    intro m
    have hqle : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hle : r m ≤ L := by
      dsimp only [r]
      simpa using mul_le_mul_of_nonneg_left hqle hL.le
    linarith
  have hSnn : ∀ m, 0 ≤ S m := by
    intro m
    dsimp only [S]
    exact tsum_nonneg fun q => spatialSummand_nonneg (hrpos m).le hu q
  have hrv_le : ∀ m, rv m ≤ a ^ (-β) := by
    intro m
    dsimp only [rv]
    have hbase : a ≤ a + L * (1 / 2 : ℝ) ^ (m + 1) := by
      have hp : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_nonneg (by norm_num) _
      have := mul_nonneg hL.le hp
      linarith
    exact Real.rpow_le_rpow_of_nonpos ha hbase (by linarith)
  have hSbd : ∀ m, S m ≤ spatialShellConstant d *
      (r m ^ 3 * u ^ (-(2 - d)) + r m ^ (1 + d)) := by
    intro m
    dsimp only [S]
    have hCspnn := spatialShellConstant_nonneg hd0 hd1
    by_cases hm : r m ≤ u
    · have h := tsum_spatial_shell_le_of_le_u (d := d) (r := r m) (u := u)
        hd0 hd1 (hrpos m) hu hu1 hm
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hCspnn)
      exact le_add_of_nonneg_right (Real.rpow_nonneg (hrpos m).le _)
    · have hm' : u ≤ r m := le_of_not_ge hm
      have h := tsum_spatial_shell_le_of_ge_u (d := d) (r := r m) (u := u)
        hd0 hd1 (hrpos m) (hrlt1 m) hu hm'
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hCspnn)
      exact le_add_of_nonneg_left
        (mul_nonneg (pow_nonneg (hrpos m).le 3) (Real.rpow_nonneg hu.le _))
  have hterm_nn : ∀ m, 0 ≤ rv m * S m :=
    fun m => mul_nonneg (Real.rpow_nonneg (by
      have hp : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_nonneg (by norm_num) _
      have := mul_nonneg hL.le hp
      linarith) _) (hSnn m)
  let A0 : ℝ := a ^ (-β) * spatialShellConstant d
  let B1 : ℝ := L ^ 3 * u ^ (-(2 - d))
  let B2 : ℝ := L ^ (1 + d)
  have hA0nn : 0 ≤ A0 := by
    dsimp only [A0]
    exact mul_nonneg (Real.rpow_nonneg ha.le _) (spatialShellConstant_nonneg hd0 hd1)
  have hB1nn : 0 ≤ B1 := by dsimp only [B1]; positivity
  have hB2nn : 0 ≤ B2 := by dsimp only [B2]; positivity
  have hgeom1 : Summable (fun m : ℕ => (1 / 8 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom2 : Summable (fun m : ℕ => ((1 / 2 : ℝ) ^ (1 + d)) ^ m) := by
    apply summable_geometric_of_lt_one (half_rpow_nonneg _)
    exact half_rpow_lt_one (by linarith)
  have hmajor_summ : Summable (fun m : ℕ =>
      A0 * (B1 * (1 / 8 : ℝ) ^ m + B2 * ((1 / 2 : ℝ) ^ (1 + d)) ^ m)) := by
    have h := ((hgeom1.mul_left B1).add (hgeom2.mul_left B2)).mul_left A0
    simpa [mul_add] using h
  refine Summable.of_nonneg_of_le hterm_nn (fun m => ?_) hmajor_summ
  have h1 : rv m * S m ≤ a ^ (-β) * S m :=
    mul_le_mul_of_nonneg_right (hrv_le m) (hSnn m)
  have h2 : a ^ (-β) * S m ≤ a ^ (-β) *
      (spatialShellConstant d * (r m ^ 3 * u ^ (-(2 - d)) + r m ^ (1 + d))) :=
    mul_le_mul_of_nonneg_left (hSbd m) (Real.rpow_nonneg ha.le _)
  have hr3 : r m ^ 3 = L ^ 3 * (1 / 8 : ℝ) ^ m := by
    dsimp only [r]
    rw [mul_pow, half_pow_cube]
  have hpow : r m ^ (1 + d) = L ^ (1 + d) * ((1 / 2 : ℝ) ^ (1 + d)) ^ m := by
    dsimp only [r]
    rw [Real.mul_rpow hL.le (pow_nonneg (by norm_num) m), half_pow_rpow]
  calc rv m * S m
      ≤ a ^ (-β) * S m := h1
    _ ≤ a ^ (-β) * (spatialShellConstant d *
          (r m ^ 3 * u ^ (-(2 - d)) + r m ^ (1 + d))) := h2
    _ = A0 * (B1 * (1 / 8 : ℝ) ^ m + B2 * ((1 / 2 : ℝ) ^ (1 + d)) ^ m) := by
        dsimp only [A0, B1, B2]
        rw [hr3, hpow]
        ring



lemma lintegral_fiberGoodK_mul_kernel_eq
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {ζ : Pos}
    (hN : 1 ≤ N) (hu : 0 ≤ u)
    (hS5 : S5FiberInput α T f χ row flow n s N i j u Z) :
    (∫⁻ z : Phase, ENNReal.ofReal (fiberGoodK α χ row flow n s N i j u Z z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
        ∂(oneParticleMeasure (f s))) =
      ENNReal.ofReal u *
        (∫⁻ z : Phase, ENNReal.ofReal
            (fiberGoodSingle 3 α χ row flow n s N i j u Z z) *
          ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
          ∂(oneParticleMeasure (f s))) +
        (∫⁻ z : Phase, ENNReal.ofReal
            (fiberGoodSingle 2 α χ row flow n s N i j u Z z) *
          ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
          ∂(oneParticleMeasure (f s))) := by
  classical
  have hposmeas : Measurable (fun z : Phase => position z - ζ) :=
    measurable_fst.sub measurable_const
  have hKmeas : Measurable (fun z : Phase =>
      ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖) :=
    ENNReal.measurable_ofReal.comp
      (((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hposmeas).norm)
  have hmeas3 : Measurable (fun z : Phase =>
      ENNReal.ofReal (fiberGoodSingle 3 α χ row flow n s N i j u Z z)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_fiberGoodSingle 3 α χ row flow n s N i j u Z hS5 hN)
  have hmeas2 : Measurable (fun z : Phase =>
      ENNReal.ofReal (fiberGoodSingle 2 α χ row flow n s N i j u Z z)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_fiberGoodSingle 2 α χ row flow n s N i j u Z hS5 hN)
  have hpt : ∀ z : Phase,
      ENNReal.ofReal (fiberGoodK α χ row flow n s N i j u Z z) *
          ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖ =
        ENNReal.ofReal u *
            (ENNReal.ofReal (fiberGoodSingle 3 α χ row flow n s N i j u Z z) *
              ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖) +
          (ENNReal.ofReal (fiberGoodSingle 2 α χ row flow n s N i j u Z z) *
            ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖) := by
    intro z
    have h3nn : 0 ≤ fiberGoodSingle 3 α χ row flow n s N i j u Z z :=
      fiberGoodSingle_nonneg 3 α χ row flow n s N i j u Z z hN
    have h2nn : 0 ≤ fiberGoodSingle 2 α χ row flow n s N i j u Z z :=
      fiberGoodSingle_nonneg 2 α χ row flow n s N i j u Z z hN
    rw [fiberGoodK_eq_combination]
    rw [ENNReal.ofReal_add (mul_nonneg hu h3nn) h2nn]
    rw [ENNReal.ofReal_mul hu]
    ring
  calc (∫⁻ z : Phase, ENNReal.ofReal (fiberGoodK α χ row flow n s N i j u Z z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
        ∂(oneParticleMeasure (f s)))
      = ∫⁻ z : Phase,
          (ENNReal.ofReal u *
              (ENNReal.ofReal (fiberGoodSingle 3 α χ row flow n s N i j u Z z) *
                ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖) +
            (ENNReal.ofReal (fiberGoodSingle 2 α χ row flow n s N i j u Z z) *
              ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖))
          ∂(oneParticleMeasure (f s)) := by
        apply lintegral_congr; intro z; exact hpt z
    _ = (∫⁻ z : Phase,
          ENNReal.ofReal u *
            (ENNReal.ofReal (fiberGoodSingle 3 α χ row flow n s N i j u Z z) *
              ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖)
          ∂(oneParticleMeasure (f s))) +
        (∫⁻ z : Phase,
          ENNReal.ofReal (fiberGoodSingle 2 α χ row flow n s N i j u Z z) *
            ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
          ∂(oneParticleMeasure (f s))) := by
        exact lintegral_add_right _ (hmeas2.mul hKmeas)
    _ = ENNReal.ofReal u *
          (∫⁻ z : Phase, ENNReal.ofReal
              (fiberGoodSingle 3 α χ row flow n s N i j u Z z) *
            ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
            ∂(oneParticleMeasure (f s))) +
        (∫⁻ z : Phase,
          ENNReal.ofReal (fiberGoodSingle 2 α χ row flow n s N i j u Z z) *
            ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
          ∂(oneParticleMeasure (f s))) := by
        congr 1
        exact lintegral_const_mul' (ENNReal.ofReal u)
          (fun z : Phase => ENNReal.ofReal
              (fiberGoodSingle 3 α χ row flow n s N i j u Z z) *
            ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖)
          (by simp : ENNReal.ofReal u ≠ ⊤)

lemma lintegral_fiberGoodSingle_kernel_le_ofReal
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ} (Z : Config N)
    (hS5 : S5FiberInput α T f χ row flow n s N i j u Z)
    {l : ℝ} (hl : (row.d : ℝ) < l) (ζ : Pos)
    (hα0 : 0 < α) (hαβ : α ≤ 2 - (row.d : ℝ)) (hd0 : 0 ≤ (row.d : ℝ))
    (hd1 : (row.d : ℝ) < 1 / 2) (hu : 0 < u) (hu1 : u < 1)
    (hR1 : 2 * signRstar row N < 1)
    {Ctp : ℝ} (hCtp_nn : 0 ≤ Ctp)
    (hCtp : ∀ {r c : ℝ}, 0 ≤ r → 0 ≤ c →
      oneParticleMeasure (f s)
        {z : Phase | fiberGood α T f χ row flow n s N i j Z z ∧
          fiberRel α χ row flow n s N i j u Z z ≤ r ∧
          ‖position z - ζ‖ ≤ c} ≤
        ENNReal.ofReal (Ctp * min (r ^ 3) (min (c ^ 3) (r ^ 3 * c ^ 3 / u ^ 3)))) :
    (∫⁻ z : Phase, ENNReal.ofReal (fiberGoodSingle l α χ row flow n s N i j u Z z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
        ∂(oneParticleMeasure (f s))) ≤
      ENNReal.ofReal
        ((∫ z : Phase, fiberGoodSingle l α χ row flow n s N i j u Z z
            ∂(oneParticleMeasure (f s))) +
          Ctp * ∑' m : ℕ,
            ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
                (-(l - (row.d : ℝ))) *
              (∑' q : ℕ, spatialSummand (row.d : ℝ)
                ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q))) := by
  classical
  have h := lintegral_fiberGoodSingle_kernel_le (hf := hf) (row := row)
    (flow := flow) (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j)
    hN hs (u := u) (Z := Z) hS5 hl ζ hα0 hαβ hd0 hd1 hu hu1 hR1 hCtp_nn hCtp
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  have hLpos : 0 < 2 * signRstar row N := by positivity
  have hβ0 : 0 < l - (row.d : ℝ) := by linarith
  have hsumm := summable_weighted_double_sum (d := (row.d : ℝ)) (a := signA row N)
    (L := 2 * signRstar row N) (u := u) (β := l - (row.d : ℝ))
    hd0 hd1 (signA_pos row hN) hLpos hR1 hu hu1 hβ0
  have hrv_nn : ∀ m : ℕ, 0 ≤ (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
      (-(l - (row.d : ℝ))) := by
    intro m
    refine Real.rpow_nonneg ?_ _
    have hp : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_nonneg (by norm_num) _
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * signRstar row N) hp
    linarith [signA_pos row hN]
  have hW_nn : ∀ m : ℕ, 0 ≤ ∑' q : ℕ, spatialSummand (row.d : ℝ)
      ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q := by
    intro m
    apply tsum_nonneg
    intro q
    have hr : 0 < (2 * signRstar row N) * (1 / 2 : ℝ) ^ m := by positivity
    exact spatialSummand_nonneg hr.le hu q
  have hterm_nn : ∀ m : ℕ, 0 ≤
      ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
          (-(l - (row.d : ℝ)))) *
        (∑' q : ℕ, spatialSummand (row.d : ℝ)
          ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q) :=
    fun m => mul_nonneg (hrv_nn m) (hW_nn m)
  have hreal_eq : (∑' m : ℕ, ENNReal.ofReal
        (((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
            (-(l - (row.d : ℝ)))) *
          (∑' q : ℕ, spatialSummand (row.d : ℝ)
            ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q))) =
      ENNReal.ofReal (∑' m : ℕ,
        ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
            (-(l - (row.d : ℝ)))) *
          (∑' q : ℕ, spatialSummand (row.d : ℝ)
            ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q)) :=
    (ENNReal.ofReal_tsum_of_nonneg hterm_nn hsumm).symm
  have hb := integrable_fiberGoodSingle l α χ row flow n s N i j u Z hf hN hs hS5 hl
  have hnn_ae : 0 ≤ᵐ[oneParticleMeasure (f s)]
      fiberGoodSingle l α χ row flow n s N i j u Z :=
    Filter.Eventually.of_forall fun z =>
      fiberGoodSingle_nonneg l α χ row flow n s N i j u Z z hN
  have hof : ENNReal.ofReal (∫ z : Phase,
        fiberGoodSingle l α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) =
      ∫⁻ z : Phase, ENNReal.ofReal (fiberGoodSingle l α χ row flow n s N i j u Z z)
        ∂(oneParticleMeasure (f s)) :=
    ofReal_integral_eq_lintegral_ofReal hb hnn_ae
  have hI_nn : 0 ≤ ∫ z : Phase, fiberGoodSingle l α χ row flow n s N i j u Z z
      ∂(oneParticleMeasure (f s)) :=
    integral_nonneg fun z => fiberGoodSingle_nonneg l α χ row flow n s N i j u Z z hN
  have hD_nn : 0 ≤ ∑' m : ℕ,
      ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
          (-(l - (row.d : ℝ)))) *
        (∑' q : ℕ, spatialSummand (row.d : ℝ)
          ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q) :=
    tsum_nonneg hterm_nn
  have hRHS_eq : (∫⁻ z : Phase,
        ENNReal.ofReal (fiberGoodSingle l α χ row flow n s N i j u Z z)
        ∂(oneParticleMeasure (f s))) +
      ENNReal.ofReal Ctp * ∑' m : ℕ, ENNReal.ofReal
        (((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
            (-(l - (row.d : ℝ)))) *
          (∑' q : ℕ, spatialSummand (row.d : ℝ)
            ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q)) =
      ENNReal.ofReal
        ((∫ z : Phase, fiberGoodSingle l α χ row flow n s N i j u Z z
            ∂(oneParticleMeasure (f s))) +
          Ctp * ∑' m : ℕ,
            ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
                (-(l - (row.d : ℝ))) *
              (∑' q : ℕ, spatialSummand (row.d : ℝ)
                ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q))) := by
    rw [← hof, hreal_eq, ← ENNReal.ofReal_mul hCtp_nn,
      ← ENNReal.ofReal_add hI_nn (mul_nonneg hCtp_nn hD_nn)]
  refine h.trans ?_
  rw [hRHS_eq]

end RieszChaos.ProofsB.S11
