module

public import RieszChaos.ProofsB.Cut.OuterAnnulusAction
public import RieszChaos.ProofsB.IndDbT01
public import RieszChaos.ProofsB.IndDbIn

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter RieszChaos.Proofs
open scoped ENNReal

set_option maxHeartbeats 740000 in
/-- **T0 bound.** `E|T0| ≤ sup|E| · C_1 h² r^d`, `T0` being the field part of the force sum. -/
theorem cut_outer_annulus_field_bound {α T h a r d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} {N : ℕ} [IsProbabilityMeasure (vlasovMeasure f s)]
    (hG : Differentiable ℝ (fun q : Phase × Phase => cut_outer_annulus_primitive T h α χ a r f Φ s q.1 q.2))
    (hN : 1 ≤ N) (CE C1 : ℝ) (hCE : 0 ≤ CE)
    (hE : ∀ x : Pos, ‖rieszField α f s x‖ ≤ CE)
    (hL1 : ∀ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w)
      ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C1 * h ^ 2 * r ^ d)) :
    ∫⁻ Z : Config N, ENNReal.ofReal |(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
        (if i ≠ j then cut_outer_annulus_g T h α χ a r f Φ s (Z i) (Z j) (rieszField α f s (position (Z i)))
          else 0)| ∂(productLaw f s N)
      ≤ ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d) := by
  set c : ℝ := (N : ℝ)⁻¹ with hc
  let g : Fin N → Fin N → Config N → ℝ := fun i j Z =>
    if i ≠ j then CE * cut_outer_annulus_sliced_grad T h α χ a r f Φ s (Z i) (Z j) else 0
  have hgm : ∀ i j, Measurable (g i j) := by
    intro i j
    by_cases hij : i ≠ j
    · have hpair : Measurable (fun Z : Config N => (Z i, Z j)) :=
        Measurable.prodMk (measurable_pi_apply i) (measurable_pi_apply j)
      have hsg := (cut_outer_annulus_sliced_meas hG).comp hpair
      simp only [g, ite_eq_left hij]
      exact measurable_const.mul hsg
    · simp only [g, ite_eq_right hij]; exact measurable_const
  have hg0 : ∀ i j Z, 0 ≤ g i j Z := by
    intro i j Z
    simp only [g]
    by_cases hij : i ≠ j
    · simp only [ite_eq_left hij]; exact mul_nonneg hCE (norm_nonneg _)
    · simp [ite_eq_right hij]
  have hpt : ∀ Z : Config N, ENNReal.ofReal |c ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
      (if i ≠ j then cut_outer_annulus_g T h α χ a r f Φ s (Z i) (Z j) (rieszField α f s (position (Z i)))
        else 0)|
      ≤ ENNReal.ofReal (c ^ 2 * ∑ i : Fin N, ∑ j : Fin N, g i j Z) := by
    intro Z
    apply ENNReal.ofReal_le_ofReal
    rw [abs_mul, abs_of_nonneg (sq_nonneg c)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => ?_))
    by_cases hij : i ≠ j
    · simp only [g, ite_eq_left hij]; rw [← Real.norm_eq_abs]
      refine (cut_outer_annulus_g_le hG (Z i) (Z j) _).trans ?_
      have hv := hE (position (Z i))
      calc _ ≤ cut_outer_annulus_sliced_grad T h α χ a r f Φ s (Z i) (Z j) * CE :=
            mul_le_mul_of_nonneg_left hv (norm_nonneg _)
        _ = CE * cut_outer_annulus_sliced_grad T h α χ a r f Φ s (Z i) (Z j) := mul_comm _ _
    · simp only [g, ite_eq_right hij, abs_zero, le_refl]
  have hK : ∀ i j, ∫⁻ Z : Config N, ENNReal.ofReal (g i j Z) ∂(productLaw f s N) ≤
      ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d) := by
    intro i j
    by_cases hij : i ≠ j
    · have hF : Measurable (fun p : Phase × Phase =>
          ENNReal.ofReal (CE * cut_outer_annulus_sliced_grad T h α χ a r f Φ s p.1 p.2)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul (cut_outer_annulus_sliced_meas hG))
      have key := inddb_pair_bound (N := N) hij
        (fun z w => ENNReal.ofReal (CE * cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w)) hF
        (ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d)) (fun z => by
          simp_rw [ENNReal.ofReal_mul hCE]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact hL1 z)
      simp only [g, ite_eq_left hij]
      exact key
    · simp only [g, ite_eq_right hij]; simp
  have hc1 : c ^ 2 * (N : ℝ) ^ 2 = 1 := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hc]; field_simp
  calc _ ≤ ∫⁻ Z : Config N, ENNReal.ofReal (c ^ 2 * ∑ i : Fin N, ∑ j : Fin N, g i j Z)
        ∂(productLaw f s N) := lintegral_mono hpt
    _ ≤ ENNReal.ofReal (c ^ 2 * (N : ℝ) ^ 2) *
        (ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d)) :=
        inddb_double_count c g hgm hg0 _ hK
    _ = ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d) := by
        rw [hc1, ENNReal.ofReal_one, one_mul]

set_option maxHeartbeats 740000 in
/-- **T1 bound.** `E|T1| ≤ C_2 r^d + sup|E| · C_1 h² r^d`, `T1` the kernel part of the force sum. -/
theorem cut_outer_annulus_diagonal_bound {α T h a r d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} {N : ℕ} [IsProbabilityMeasure (vlasovMeasure f s)]
    (hα : IsRieszExponent α)
    (hG : Differentiable ℝ (fun q : Phase × Phase => cut_outer_annulus_primitive T h α χ a r f Φ s q.1 q.2))
    (hN : 1 ≤ N) (CE C1 C2 : ℝ) (hCE : 0 ≤ CE)
    (hE : ∀ x : Pos, ‖rieszField α f s x‖ ≤ CE)
    (hL1 : ∀ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w)
      ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C1 * h ^ 2 * r ^ d))
    (hW : ∀ (z : Phase) (ζ : Pos), ∫⁻ w : Phase, ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w *
        ‖rieszKernel α (position w - ζ)‖) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C2 * r ^ d)) :
    ∫⁻ Z : Config N, ENNReal.ofReal |(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
        (if i ≠ j then cut_outer_annulus_g T h α χ a r f Φ s (Z i) (Z j)
          (rieszKernel α (position (Z i) - position (Z j)) - rieszField α f s (position (Z i)))
          else 0)| ∂(productLaw f s N)
      ≤ ENNReal.ofReal (C2 * r ^ d) + ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d) := by
  have hα0 : 0 < α := by linarith [hα.1]
  set c : ℝ := (N : ℝ)⁻¹ with hc
  let g : Fin N → Fin N → Config N → ℝ := fun i j Z =>
    if i ≠ j then cut_outer_annulus_sliced_grad T h α χ a r f Φ s (Z i) (Z j) *
      (‖rieszKernel α (position (Z i) - position (Z j))‖ + CE) else 0
  have hgm : ∀ i j, Measurable (g i j) := by
    intro i j
    by_cases hij : i ≠ j
    · have hpair : Measurable (fun Z : Config N => (Z i, Z j)) :=
        Measurable.prodMk (measurable_pi_apply i) (measurable_pi_apply j)
      have hsg := (cut_outer_annulus_sliced_meas hG).comp hpair
      have hpos : Measurable (fun Z : Config N => (position (Z i), position (Z j))) :=
        Measurable.prodMk (measurable_fst.comp (measurable_pi_apply i))
          (measurable_fst.comp (measurable_pi_apply j))
      have hdiff : Measurable (fun Z : Config N => position (Z i) - position (Z j)) :=
        (continuous_fst.sub continuous_snd).measurable.comp hpos
      have hkm : Measurable (fun Z : Config N =>
          ‖rieszKernel α (position (Z i) - position (Z j))‖) :=
        Measurable.norm (Measurable.comp (indd_kernel_meas α) hdiff)
      have hsum : Measurable (fun Z : Config N =>
          ‖rieszKernel α (position (Z i) - position (Z j))‖ + CE) :=
        Measurable.add_const hkm CE
      have hprod := Measurable.mul hsg hsum
      simp only [g, ite_eq_left hij]
      exact hprod
    · simp only [g, ite_eq_right hij]; exact measurable_const
  have hg0 : ∀ i j Z, 0 ≤ g i j Z := by
    intro i j Z
    simp only [g]
    by_cases hij : i ≠ j
    · simp only [ite_eq_left hij]
      exact mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) hCE)
    · simp [ite_eq_right hij]
  have hpt : ∀ Z : Config N, ENNReal.ofReal |c ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
      (if i ≠ j then cut_outer_annulus_g T h α χ a r f Φ s (Z i) (Z j)
        (rieszKernel α (position (Z i) - position (Z j)) - rieszField α f s (position (Z i)))
        else 0)| ≤ ENNReal.ofReal (c ^ 2 * ∑ i : Fin N, ∑ j : Fin N, g i j Z) := by
    intro Z
    apply ENNReal.ofReal_le_ofReal
    rw [abs_mul, abs_of_nonneg (sq_nonneg c)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => ?_))
    by_cases hij : i ≠ j
    · simp only [g, ite_eq_left hij]; rw [← Real.norm_eq_abs]
      refine (cut_outer_annulus_g_le hG (Z i) (Z j) _).trans ?_
      have hv : ‖rieszKernel α (position (Z i) - position (Z j)) -
          rieszField α f s (position (Z i))‖ ≤
          ‖rieszKernel α (position (Z i) - position (Z j))‖ + CE :=
        by
          have h1 := norm_sub_le (rieszKernel α (position (Z i) - position (Z j)))
            (rieszField α f s (position (Z i)))
          have h2 := hE (position (Z i))
          linarith
      exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    · simp only [g, ite_eq_right hij, abs_zero, le_refl]
  have hK : ∀ i j, ∫⁻ Z : Config N, ENNReal.ofReal (g i j Z) ∂(productLaw f s N) ≤
      ENNReal.ofReal (C2 * r ^ d) + ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d) := by
    intro i j
    by_cases hij : i ≠ j
    · have hF : Measurable (fun p : Phase × Phase =>
          ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s p.1 p.2 *
            (‖rieszKernel α (position p.1 - position p.2)‖ + CE))) := by
        refine ENNReal.measurable_ofReal.comp ?_
        refine (cut_outer_annulus_sliced_meas hG).mul ?_
        exact (measurable_norm.comp ((indd_kernel_meas α).comp
          ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))).add_const CE
      have hin : ∀ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w *
          (‖rieszKernel α (position z - position w)‖ + CE)) ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal (C2 * r ^ d) + ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d) := by
        intro z
        have hsym : ∀ w : Phase, ‖rieszKernel α (position z - position w)‖ =
            ‖rieszKernel α (position w - position z)‖ := fun w => by
          rw [← neg_sub (position w) (position z), inddb_kernel_norm_neg hα0]
        have hpt2 : ∀ w : Phase, ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w *
            (‖rieszKernel α (position z - position w)‖ + CE)) ≤
            ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w *
              ‖rieszKernel α (position w - position z)‖) +
            ENNReal.ofReal CE * ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w) := by
          intro w
          rw [hsym w]
          exact inddb_ofReal_split _ _ _ (norm_nonneg _) hCE
        have hAm : Measurable (fun w : Phase => ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w *
            ‖rieszKernel α (position w - position z)‖)) := by
          refine ENNReal.measurable_ofReal.comp ?_
          refine ((cut_outer_annulus_sliced_meas hG).comp (measurable_const.prodMk measurable_id)).mul ?_
          exact measurable_norm.comp ((indd_kernel_meas α).comp
            (measurable_fst.sub measurable_const))
        calc _ ≤ ∫⁻ w : Phase, (ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w *
                ‖rieszKernel α (position w - position z)‖) +
              ENNReal.ofReal CE * ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w))
              ∂(vlasovMeasure f s) := lintegral_mono hpt2
          _ = (∫⁻ w : Phase, ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w *
                ‖rieszKernel α (position w - position z)‖) ∂(vlasovMeasure f s)) +
              ∫⁻ w : Phase, ENNReal.ofReal CE * ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w)
                ∂(vlasovMeasure f s) := lintegral_add_left hAm _
          _ ≤ ENNReal.ofReal (C2 * r ^ d) + ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d) := by
            refine add_le_add (hW z (position z)) ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
            exact hL1 z
      have key := inddb_pair_bound (N := N) hij
        (fun z w => ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w *
          (‖rieszKernel α (position z - position w)‖ + CE))) hF _ hin
      simp only [g, ite_eq_left hij]
      exact key
    · simp only [g, ite_eq_right hij]; simp
  have hc1 : c ^ 2 * (N : ℝ) ^ 2 = 1 := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hc]; field_simp
  calc _ ≤ ∫⁻ Z : Config N, ENNReal.ofReal (c ^ 2 * ∑ i : Fin N, ∑ j : Fin N, g i j Z)
        ∂(productLaw f s N) := lintegral_mono hpt
    _ ≤ ENNReal.ofReal (c ^ 2 * (N : ℝ) ^ 2) * (ENNReal.ofReal (C2 * r ^ d) +
        ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d)) :=
        inddb_double_count c g hgm hg0 _ hK
    _ = ENNReal.ofReal (C2 * r ^ d) + ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d) := by
        rw [hc1, ENNReal.ofReal_one, one_mul]
set_option maxHeartbeats 740000 in
theorem cut_outer_annulus_near_bound {α T h a r b d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} {N : ℕ} [IsProbabilityMeasure (vlasovMeasure f s)]
    (hG : Differentiable ℝ (fun q : Phase × Phase => cut_outer_annulus_primitive T h α χ a r f Φ s q.1 q.2))
    (hN : 1 ≤ N) (C1 Ck : ℝ) (hC1 : 0 ≤ C1) (hCk0 : 0 ≤ Ck)
    (hr : 0 ≤ r) (hb : 0 < b) (hb1 : b ≤ 1) (hd : d ≤ 2 - α)
    (hL1 : ∀ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w)
      ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C1 * h ^ 2 * r ^ d))
    (hCk : ∀ x : Pos, ∫⁻ z : Phase, ENNReal.ofReal (‖ind_Kin α b (x - position z)‖)
      ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (Ck * b ^ (3 - α))) :
    ∫⁻ Z : Config N, ENNReal.ofReal |(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (if i ≠ j ∧ j ≠ k ∧ i ≠ k then cut_outer_annulus_g T h α χ a r f Φ s (Z i) (Z j)
          (ind_kin α f b s (Z i) (Z k)) else 0)| ∂(productLaw f s N)
      ≤ ENNReal.ofReal ((N : ℝ) * (C1 * h ^ 2 * r ^ d) * (2 * Ck * b ^ (1 + d))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hcN : ((N : ℝ)⁻¹) ^ 2 * (N : ℝ) ^ 3 = N := by
    field_simp <;> ring
  have hX0 : 0 ≤ C1 * h ^ 2 * r ^ d :=
    mul_nonneg (mul_nonneg hC1 (sq_nonneg h)) (Real.rpow_nonneg hr d)
  have hKb0 : 0 ≤ 2 * Ck * b ^ (1 + d) :=
    mul_nonneg (mul_nonneg (by norm_num) hCk0) (Real.rpow_nonneg hb.le _)
  have hpow : b ^ (3 - α) ≤ b ^ (1 + d) :=
    Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith)
  -- per-s kernel integral bound
  have hKb : ∀ z : Phase, ∫⁻ u : Phase, ENNReal.ofReal (‖ind_kin α f b s z u‖)
      ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (2 * Ck * b ^ (1 + d)) := by
    intro z
    refine (inddb_ind_kin_lintegral_le (T := T) Ck hCk0 hCk hb z).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hCk0)
  set c : ℝ := (N : ℝ)⁻¹ with hc
  let g : Fin N → Fin N → Fin N → Config N → ℝ := fun i j k Z =>
    if i ≠ j ∧ j ≠ k ∧ i ≠ k then cut_outer_annulus_sliced_grad T h α χ a r f Φ s (Z i) (Z j) *
      ‖ind_kin α f b s (Z i) (Z k)‖ else 0
  have hgm : ∀ i j k, Measurable (g i j k) := by
    intro i j k
    by_cases hc3 : i ≠ j ∧ j ≠ k ∧ i ≠ k
    · have hpij : Measurable (fun Z : Config N => (Z i, Z j)) :=
        Measurable.prodMk (measurable_pi_apply i) (measurable_pi_apply j)
      have hpik : Measurable (fun Z : Config N => (Z i, Z k)) :=
        Measurable.prodMk (measurable_pi_apply i) (measurable_pi_apply k)
      have hsg := (cut_outer_annulus_sliced_meas hG).comp hpij
      have hkin := (inddb_ind_kin_meas (f := f) (s := s) α b).comp hpik
      simp only [g, ite_eq_left hc3]
      exact hsg.mul (measurable_norm.comp hkin)
    · simp only [g, ite_eq_right hc3]; exact measurable_const
  have hg0 : ∀ i j k Z, 0 ≤ g i j k Z := by
    intro i j k Z
    by_cases hc3 : i ≠ j ∧ j ≠ k ∧ i ≠ k
    · simp only [g, ite_eq_left hc3]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · simp only [g, ite_eq_right hc3, le_refl]
  have hpt : ∀ Z : Config N, ENNReal.ofReal |c ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then cut_outer_annulus_g T h α χ a r f Φ s (Z i) (Z j)
        (ind_kin α f b s (Z i) (Z k)) else 0)|
      ≤ ENNReal.ofReal (c ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, g i j k Z) := by
    intro Z
    apply ENNReal.ofReal_le_ofReal
    rw [abs_mul, abs_of_nonneg (sq_nonneg c)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ => ?_)))
    by_cases hc3 : i ≠ j ∧ j ≠ k ∧ i ≠ k
    · simp only [g, ite_eq_left hc3]
      rw [← Real.norm_eq_abs]
      exact cut_outer_annulus_g_le hG (Z i) (Z j) _
    · simp only [g, ite_eq_right hc3, abs_zero, le_refl]
  have hK : ∀ i j k, ∫⁻ Z : Config N, ENNReal.ofReal (g i j k Z) ∂(productLaw f s N) ≤
      ENNReal.ofReal (C1 * h ^ 2 * r ^ d) * ENNReal.ofReal (2 * Ck * b ^ (1 + d)) := by
    intro i j k
    by_cases hc3 : i ≠ j ∧ j ≠ k ∧ i ≠ k
    · obtain ⟨hij, hjk, hik⟩ := hc3
      have hF : Measurable (fun p : Phase × Phase × Phase =>
          ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s p.1 p.2.1 *
            ‖ind_kin α f b s p.1 p.2.2‖)) := by
        have hp1 : Measurable (fun p : Phase × Phase × Phase => (p.1, p.2.1)) :=
          measurable_fst.prodMk (measurable_fst.comp measurable_snd)
        have hp2 : Measurable (fun p : Phase × Phase × Phase => (p.1, p.2.2)) :=
          measurable_fst.prodMk (measurable_snd.comp measurable_snd)
        have hA := (cut_outer_annulus_sliced_meas hG).comp hp1
        have hB := (inddb_ind_kin_meas (f := f) (s := s) α b).comp hp2
        exact ENNReal.measurable_ofReal.comp (hA.mul (measurable_norm.comp hB))
      have heq : ∀ Z : Config N, ENNReal.ofReal (g i j k Z) =
          ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s (Z i) (Z j) * ‖ind_kin α f b s (Z i) (Z k)‖) := by
        intro Z
        simp only [g, ite_eq_left (And.intro hij (And.intro hjk hik))]
      have hint := inddb_triple_lintegral (f := f) (s := s) hij hik hjk
        (fun z w u => ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w * ‖ind_kin α f b s z u‖)) hF
      calc ∫⁻ Z : Config N, ENNReal.ofReal (g i j k Z) ∂(productLaw f s N)
          = ∫⁻ Z : Config N, ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s (Z i) (Z j) *
              ‖ind_kin α f b s (Z i) (Z k)‖) ∂(productLaw f s N) := lintegral_congr heq
        _ = ∫⁻ z : Phase, ∫⁻ w : Phase, ∫⁻ u : Phase,
              ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w * ‖ind_kin α f b s z u‖)
                ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) := hint
        _ ≤ ∫⁻ z : Phase, ENNReal.ofReal (C1 * h ^ 2 * r ^ d) *
              ENNReal.ofReal (2 * Ck * b ^ (1 + d)) ∂(vlasovMeasure f s) := by
          refine lintegral_mono (fun z => ?_)
          have step1 : ∀ w : Phase, ∫⁻ u : Phase,
              ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w * ‖ind_kin α f b s z u‖)
                ∂(vlasovMeasure f s) =
              ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w) *
                ∫⁻ u : Phase, ENNReal.ofReal (‖ind_kin α f b s z u‖) ∂(vlasovMeasure f s) := by
            intro w
            simp_rw [ENNReal.ofReal_mul (show 0 ≤ cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w from norm_nonneg _)]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          have hIne : ∫⁻ u : Phase, ENNReal.ofReal (‖ind_kin α f b s z u‖) ∂(vlasovMeasure f s)
              ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hKb z)
          simp_rw [step1]
          rw [lintegral_mul_const' _ _ hIne]
          exact mul_le_mul' (hL1 z) (hKb z)
        _ = ENNReal.ofReal (C1 * h ^ 2 * r ^ d) * ENNReal.ofReal (2 * Ck * b ^ (1 + d)) := by
          rw [lintegral_const, measure_univ, mul_one]
    · simp only [g, ite_eq_right hc3]; simp
  have hcount := inddb_triple_count c g hgm hg0 _ hK
  have e1 : ENNReal.ofReal ((N : ℝ) * (C1 * h ^ 2 * r ^ d) * (2 * Ck * b ^ (1 + d))) =
      ENNReal.ofReal N * ENNReal.ofReal (C1 * h ^ 2 * r ^ d) *
        ENNReal.ofReal (2 * Ck * b ^ (1 + d)) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hNpos.le hX0) , ENNReal.ofReal_mul hNpos.le]
  calc _ ≤ ∫⁻ Z : Config N, ENNReal.ofReal (c ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          g i j k Z) ∂(productLaw f s N) := lintegral_mono hpt
    _ ≤ ENNReal.ofReal (c ^ 2 * (N : ℝ) ^ 3) * (ENNReal.ofReal (C1 * h ^ 2 * r ^ d) *
          ENNReal.ofReal (2 * Ck * b ^ (1 + d))) := hcount
    _ = ENNReal.ofReal ((N : ℝ) * (C1 * h ^ 2 * r ^ d) * (2 * Ck * b ^ (1 + d))) := by
        rw [e1, hc, hcN]; ring

end RieszChaos.ProofsB
