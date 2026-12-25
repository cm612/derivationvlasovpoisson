module

public import RieszChaos.ProofsB.IndDbPi
public import RieszChaos.ProofsB.IndDbMeas
public import RieszChaos.ProofsB.IndDT01

@[expose] public section

/-!
# The bounds of the field terms `T0` and `T1` (`IndDb`, tasks 2 and 3)

* `inddb_pair_bound`: pair bound for `∫⁻ F(Z i, Z k) dP_N` from an inner `L¹` bound;
* `inddb_double_count`: `∫⁻ ofReal (c² Σ_i Σ_j g_ij) dP_N ≤ ofReal (c² N²) · K` from pair bounds;
* `inddb_T0_bound`: `E|T0| ≤ sup|E| · C h² r^d` (`T0 = -N⁻² Σ_{i≠j} g_ij(E(x_i))`);
* `inddb_T1_bound`: `E|T1| ≤ C r^d + sup|E| · C h² r^d`
  (`T1 = N⁻² Σ_{i≠j} g_ij(K(x_i - x_j) - E(x_i))`).
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Pair bound: `∫⁻ F(Z i, Z k) dP_N ≤ B` if the inner integral is bounded by `B`. -/
theorem inddb_pair_bound {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure f s)] {i k : Fin N} (hik : i ≠ k)
    (F : Phase → Phase → ℝ≥0∞) (hF : Measurable (fun p : Phase × Phase => F p.1 p.2))
    (B : ℝ≥0∞) (hB : ∀ z : Phase, ∫⁻ w : Phase, F z w ∂(vlasovMeasure f s) ≤ B) :
    ∫⁻ Z : Config N, F (Z i) (Z k) ∂(productLaw f s N) ≤ B := by
  rw [inddb_pair_lintegral hik F hF]
  calc _ ≤ ∫⁻ _z : Phase, B ∂(vlasovMeasure f s) := lintegral_mono hB
    _ = B := by simp

/-- Double sum over pairs with an `N⁻²`-type prefactor. -/
theorem inddb_double_count {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure f s)] (c : ℝ)
    (g : Fin N → Fin N → Config N → ℝ) (hgm : ∀ i j, Measurable (g i j))
    (hg0 : ∀ i j Z, 0 ≤ g i j Z) (K : ℝ≥0∞)
    (hK : ∀ i j, ∫⁻ Z : Config N, ENNReal.ofReal (g i j Z) ∂(productLaw f s N) ≤ K) :
    ∫⁻ Z : Config N, ENNReal.ofReal (c ^ 2 * ∑ i : Fin N, ∑ j : Fin N, g i j Z)
        ∂(productLaw f s N) ≤ ENNReal.ofReal (c ^ 2 * (N : ℝ) ^ 2) * K := by
  have h1 : ∀ Z : Config N, ENNReal.ofReal (c ^ 2 * ∑ i : Fin N, ∑ j : Fin N, g i j Z) =
      ENNReal.ofReal (c ^ 2) * ∑ i : Fin N, ∑ j : Fin N, ENNReal.ofReal (g i j Z) := by
    intro Z
    rw [ENNReal.ofReal_mul (sq_nonneg c),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hg0 i j Z)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hg0 i j Z)]
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsum : ∫⁻ Z : Config N, ∑ i : Fin N, ∑ j : Fin N, ENNReal.ofReal (g i j Z)
      ∂(productLaw f s N) = ∑ i : Fin N, ∑ j : Fin N,
        ∫⁻ Z : Config N, ENNReal.ofReal (g i j Z) ∂(productLaw f s N) := by
    rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _
      (fun j _ => (hgm i j).ennreal_ofReal))]
    apply Finset.sum_congr rfl
    intro i _
    rw [lintegral_finsetSum _ (fun j _ => (hgm i j).ennreal_ofReal)]
  rw [hsum]
  calc ENNReal.ofReal (c ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
        ∫⁻ Z : Config N, ENNReal.ofReal (g i j Z) ∂(productLaw f s N)
      ≤ ENNReal.ofReal (c ^ 2) * ∑ _i : Fin N, ∑ _j : Fin N, K := by
        gcongr with i _ j _
        exact hK i j
    _ = ENNReal.ofReal (c ^ 2 * (N : ℝ) ^ 2) * K := by
        rw [ENNReal.ofReal_mul (sq_nonneg c)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show ((N : ℝ) ^ 2) = ((N * N : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
        push_cast
        ring

/-- Pointwise: `|Σ_{i≠j} G_ij(v_ij)| ≤ Σ_{i≠j} sG_ij · ‖v_ij‖`-type bound helper. -/
theorem inddb_ite_abs_le {p : Prop} [Decidable p] {x : ℝ} {y : ℝ} (hxy : |x| ≤ y)
    (_hy : 0 ≤ y) : |(if p then x else 0)| ≤ (if p then y else 0) := by
  by_cases h : p
  · simp only [h, if_true]; exact hxy
  · simp [h]

/-- The velocity gradient is nonnegative. -/
theorem inddb_shlGrad_nonneg {α T h r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} (z w : Phase) :
    0 ≤ shlGrad T h α χ r f Φ s z w := by
  unfold shlGrad; exact norm_nonneg _

/-- `‖K(-u)‖ = ‖K(u)‖`. -/
theorem inddb_kernel_norm_neg {α : ℝ} (hα0 : 0 < α) (u : Pos) :
    ‖rieszKernel α (-u)‖ = ‖rieszKernel α u‖ := by
  rw [indb_kernel_norm_eq hα0, indb_kernel_norm_eq hα0, norm_neg]

/-- Elementary split: `ofReal (a (b + c)) ≤ ofReal (a b) + ofReal c · ofReal a` for `a, c ≥ 0`. -/
theorem inddb_ofReal_split (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ENNReal.ofReal (a * (b + c)) ≤ ENNReal.ofReal (a * b) + ENNReal.ofReal c * ENNReal.ofReal a := by
  rw [← ENNReal.ofReal_mul hc, mul_comm c a]
  exact le_trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))) ENNReal.ofReal_add_le

set_option maxHeartbeats 800000 in
/-- **T0 bound.** `E|T0| ≤ sup|E| · C_1 h² r^d`, `T0` being the field part of the force sum. -/
theorem inddb_T0_bound {α T h r d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} {N : ℕ} [IsProbabilityMeasure (vlasovMeasure f s)]
    (hG : Differentiable ℝ (fun q : Phase × Phase => shlP T h α χ r f Φ s q.1 q.2))
    (hN : 1 ≤ N) (CE C1 : ℝ) (hCE : 0 ≤ CE)
    (hE : ∀ x : Pos, ‖rieszField α f s x‖ ≤ CE)
    (hL1 : ∀ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal (shlGrad T h α χ r f Φ s z w)
      ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C1 * h ^ 2 * r ^ d)) :
    ∫⁻ Z : Config N, ENNReal.ofReal |(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
        (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j) (rieszField α f s (position (Z i)))
          else 0)| ∂(productLaw f s N)
      ≤ ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d) := by
  set c : ℝ := (N : ℝ)⁻¹ with hc
  let g : Fin N → Fin N → Config N → ℝ := fun i j Z =>
    if i ≠ j then CE * shlGrad T h α χ r f Φ s (Z i) (Z j) else 0
  have hgm : ∀ i j, Measurable (g i j) := by
    intro i j
    by_cases hij : i ≠ j
    · have hpair : Measurable (fun Z : Config N => (Z i, Z j)) :=
        Measurable.prodMk (measurable_pi_apply i) (measurable_pi_apply j)
      have hsg := (inddb_shlGrad_meas hG).comp hpair
      simp only [g, if_pos hij]
      exact measurable_const.mul hsg
    · simp only [g, if_neg hij]; exact measurable_const
  have hg0 : ∀ i j Z, 0 ≤ g i j Z := by
    intro i j Z
    simp only [g]
    by_cases hij : i ≠ j
    · simp only [if_pos hij]; exact mul_nonneg hCE (inddb_shlGrad_nonneg _ _)
    · simp [if_neg hij]
  have hpt : ∀ Z : Config N, ENNReal.ofReal |c ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
      (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j) (rieszField α f s (position (Z i)))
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
    · simp only [g, if_pos hij]; rw [← Real.norm_eq_abs]
      refine (indd_ind_g_le hG (Z i) (Z j) _).trans ?_
      have hv := hE (position (Z i))
      calc _ ≤ shlGrad T h α χ r f Φ s (Z i) (Z j) * CE :=
            mul_le_mul_of_nonneg_left hv (inddb_shlGrad_nonneg _ _)
        _ = CE * shlGrad T h α χ r f Φ s (Z i) (Z j) := mul_comm _ _
    · simp only [g, if_neg hij, abs_zero, le_refl]
  have hK : ∀ i j, ∫⁻ Z : Config N, ENNReal.ofReal (g i j Z) ∂(productLaw f s N) ≤
      ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d) := by
    intro i j
    by_cases hij : i ≠ j
    · have hF : Measurable (fun p : Phase × Phase =>
          ENNReal.ofReal (CE * shlGrad T h α χ r f Φ s p.1 p.2)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul (inddb_shlGrad_meas hG))
      have key := inddb_pair_bound (N := N) hij
        (fun z w => ENNReal.ofReal (CE * shlGrad T h α χ r f Φ s z w)) hF
        (ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d)) (fun z => by
          simp_rw [ENNReal.ofReal_mul hCE]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact hL1 z)
      simp only [g, if_pos hij]
      exact key
    · simp only [g, if_neg hij]; simp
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

set_option maxHeartbeats 800000 in
/-- **T1 bound.** `E|T1| ≤ C_2 r^d + sup|E| · C_1 h² r^d`, `T1` the kernel part of the force sum. -/
theorem inddb_T1_bound {α T h r d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} {N : ℕ} [IsProbabilityMeasure (vlasovMeasure f s)]
    (hα : IsRieszExponent α)
    (hG : Differentiable ℝ (fun q : Phase × Phase => shlP T h α χ r f Φ s q.1 q.2))
    (hN : 1 ≤ N) (CE C1 C2 : ℝ) (hCE : 0 ≤ CE)
    (hE : ∀ x : Pos, ‖rieszField α f s x‖ ≤ CE)
    (hL1 : ∀ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal (shlGrad T h α χ r f Φ s z w)
      ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C1 * h ^ 2 * r ^ d))
    (hW : ∀ (z : Phase) (ζ : Pos), ∫⁻ w : Phase, ENNReal.ofReal (shlGrad T h α χ r f Φ s z w *
        ‖rieszKernel α (position w - ζ)‖) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C2 * r ^ d)) :
    ∫⁻ Z : Config N, ENNReal.ofReal |(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
        (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j)
          (rieszKernel α (position (Z i) - position (Z j)) - rieszField α f s (position (Z i)))
          else 0)| ∂(productLaw f s N)
      ≤ ENNReal.ofReal (C2 * r ^ d) + ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d) := by
  have hα0 : 0 < α := by linarith [hα.1]
  set c : ℝ := (N : ℝ)⁻¹ with hc
  let g : Fin N → Fin N → Config N → ℝ := fun i j Z =>
    if i ≠ j then shlGrad T h α χ r f Φ s (Z i) (Z j) *
      (‖rieszKernel α (position (Z i) - position (Z j))‖ + CE) else 0
  have hgm : ∀ i j, Measurable (g i j) := by
    intro i j
    by_cases hij : i ≠ j
    · have hpair : Measurable (fun Z : Config N => (Z i, Z j)) :=
        Measurable.prodMk (measurable_pi_apply i) (measurable_pi_apply j)
      have hsg := (inddb_shlGrad_meas hG).comp hpair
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
      simp only [g, if_pos hij]
      exact hprod
    · simp only [g, if_neg hij]; exact measurable_const
  have hg0 : ∀ i j Z, 0 ≤ g i j Z := by
    intro i j Z
    simp only [g]
    by_cases hij : i ≠ j
    · simp only [if_pos hij]
      exact mul_nonneg (inddb_shlGrad_nonneg _ _) (add_nonneg (norm_nonneg _) hCE)
    · simp [if_neg hij]
  have hpt : ∀ Z : Config N, ENNReal.ofReal |c ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
      (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j)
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
    · simp only [g, if_pos hij]; rw [← Real.norm_eq_abs]
      refine (indd_ind_g_le hG (Z i) (Z j) _).trans ?_
      have hv : ‖rieszKernel α (position (Z i) - position (Z j)) -
          rieszField α f s (position (Z i))‖ ≤
          ‖rieszKernel α (position (Z i) - position (Z j))‖ + CE :=
        by
          have h1 := norm_sub_le (rieszKernel α (position (Z i) - position (Z j)))
            (rieszField α f s (position (Z i)))
          have h2 := hE (position (Z i))
          linarith
      exact mul_le_mul_of_nonneg_left hv (inddb_shlGrad_nonneg _ _)
    · simp only [g, if_neg hij, abs_zero, le_refl]
  have hK : ∀ i j, ∫⁻ Z : Config N, ENNReal.ofReal (g i j Z) ∂(productLaw f s N) ≤
      ENNReal.ofReal (C2 * r ^ d) + ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d) := by
    intro i j
    by_cases hij : i ≠ j
    · have hF : Measurable (fun p : Phase × Phase =>
          ENNReal.ofReal (shlGrad T h α χ r f Φ s p.1 p.2 *
            (‖rieszKernel α (position p.1 - position p.2)‖ + CE))) := by
        refine ENNReal.measurable_ofReal.comp ?_
        refine (inddb_shlGrad_meas hG).mul ?_
        exact (measurable_norm.comp ((indd_kernel_meas α).comp
          ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))).add_const CE
      have hin : ∀ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal (shlGrad T h α χ r f Φ s z w *
          (‖rieszKernel α (position z - position w)‖ + CE)) ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal (C2 * r ^ d) + ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d) := by
        intro z
        have hsym : ∀ w : Phase, ‖rieszKernel α (position z - position w)‖ =
            ‖rieszKernel α (position w - position z)‖ := fun w => by
          rw [← neg_sub (position w) (position z), inddb_kernel_norm_neg hα0]
        have hpt2 : ∀ w : Phase, ENNReal.ofReal (shlGrad T h α χ r f Φ s z w *
            (‖rieszKernel α (position z - position w)‖ + CE)) ≤
            ENNReal.ofReal (shlGrad T h α χ r f Φ s z w *
              ‖rieszKernel α (position w - position z)‖) +
            ENNReal.ofReal CE * ENNReal.ofReal (shlGrad T h α χ r f Φ s z w) := by
          intro w
          rw [hsym w]
          exact inddb_ofReal_split _ _ _ (inddb_shlGrad_nonneg _ _) hCE
        have hAm : Measurable (fun w : Phase => ENNReal.ofReal (shlGrad T h α χ r f Φ s z w *
            ‖rieszKernel α (position w - position z)‖)) := by
          refine ENNReal.measurable_ofReal.comp ?_
          refine ((inddb_shlGrad_meas hG).comp (measurable_const.prodMk measurable_id)).mul ?_
          exact measurable_norm.comp ((indd_kernel_meas α).comp
            (measurable_fst.sub measurable_const))
        calc _ ≤ ∫⁻ w : Phase, (ENNReal.ofReal (shlGrad T h α χ r f Φ s z w *
                ‖rieszKernel α (position w - position z)‖) +
              ENNReal.ofReal CE * ENNReal.ofReal (shlGrad T h α χ r f Φ s z w))
              ∂(vlasovMeasure f s) := lintegral_mono hpt2
          _ = (∫⁻ w : Phase, ENNReal.ofReal (shlGrad T h α χ r f Φ s z w *
                ‖rieszKernel α (position w - position z)‖) ∂(vlasovMeasure f s)) +
              ∫⁻ w : Phase, ENNReal.ofReal CE * ENNReal.ofReal (shlGrad T h α χ r f Φ s z w)
                ∂(vlasovMeasure f s) := lintegral_add_left hAm _
          _ ≤ ENNReal.ofReal (C2 * r ^ d) + ENNReal.ofReal CE * ENNReal.ofReal (C1 * h ^ 2 * r ^ d) := by
            refine add_le_add (hW z (position z)) ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
            exact hL1 z
      have key := inddb_pair_bound (N := N) hij
        (fun z w => ENNReal.ofReal (shlGrad T h α χ r f Φ s z w *
          (‖rieszKernel α (position z - position w)‖ + CE))) hF _ hin
      simp only [g, if_pos hij]
      exact key
    · simp only [g, if_neg hij]; simp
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

end RieszChaos.ProofsB
