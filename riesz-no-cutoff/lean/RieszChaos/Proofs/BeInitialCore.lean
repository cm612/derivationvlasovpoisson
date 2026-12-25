module

public import RieszChaos.Proofs.BeInitialOp
public import RieszChaos.Proofs.BeTerminal
public import RieszChaos.Proofs.BeKernelAlg

/-!
# Core of the initial-time backward identity

For abstract represented families `Kc` (generator kernels) and `Pk` (kernels of `P`), the
difference `Pk s' - Pk s` is the time integral of the kernel `bi_Gk` of the operator
`-b + T^*P + PT`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

section Core

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- The operator `1 - U_{t,x}^* U_{t,x}` as a function of `x`. -/
noncomputable def bi_Pg (Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) (t x : ℝ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  1 - (pr_U Tx t x)† * pr_U Tx t x

/-- The operator integrand `-b_u + T_u^* P_u + P_u T_u`. -/
noncomputable def bi_Gop (Tx Pc : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) (u : ℝ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  -(Tx u + (Tx u)†) + (Tx u)† * Pc u + Pc u * Tx u

/-- The kernel of the integrand `bi_Gop`. -/
noncomputable def bi_Gk (μ : Measure Phase) (Kc Pk : ℝ → Phase → Phase → ℝ) (u : ℝ)
    (z z' : Phase) : ℝ :=
  -(Kc u z z' + transposedKernel (Kc u) z z') +
    kernelComposition μ (transposedKernel (Kc u)) (Pk u) z z' +
    kernelComposition μ (Pk u) (Kc u) z z'

lemma bi_slice {Y : Type*} [TopologicalSpace Y] {F : Y → Phase → Phase → ℝ}
    (h : Continuous fun q : Y × (Phase × Phase) => F q.1 q.2.1 q.2.2) (y : Y) :
    Continuous fun p : Phase × Phase => F y p.1 p.2 :=
  h.comp (continuous_const.prodMk continuous_id)

lemma bi_transpose_cont {Y : Type*} [TopologicalSpace Y] {K : Y → Phase → Phase → ℝ}
    (h : Continuous fun q : Y × (Phase × Phase) => K q.1 q.2.1 q.2.2) :
    Continuous fun q : Y × (Phase × Phase) => transposedKernel (K q.1) q.2.1 q.2.2 :=
  h.comp (by fun_prop : Continuous fun q : Y × (Phase × Phase) => (q.1, q.2.2, q.2.1))

lemma bi_int_bound {G H : Phase → Phase → ℝ} {CG CH : ℝ}
    (hG : ∀ z w, |G z w| ≤ CG) (hH : ∀ w z', |H w z'| ≤ CH) (z z' : Phase) :
    |∫ w, G z w * H w z' ∂μ| ≤ CG * CH := by
  have hb : ∀ w, ‖G z w * H w z'‖ ≤ CG * CH := by
    intro w
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hG z w) (hH w z') (abs_nonneg _) ((abs_nonneg _).trans (hG z w))
  have h := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hb)
  rw [Real.norm_eq_abs] at h
  simpa [probReal_univ] using h

lemma bi_Gk_cont {Kc Pk : ℝ → Phase → Phase → ℝ} {CK CP : ℝ}
    (hKc : Continuous fun q : ℝ × (Phase × Phase) => Kc q.1 q.2.1 q.2.2)
    (hKb : ∀ r z z', |Kc r z z'| ≤ CK)
    (hPk : Continuous fun q : ℝ × (Phase × Phase) => Pk q.1 q.2.1 q.2.2)
    (hPb : ∀ r z z', |Pk r z z'| ≤ CP) :
    Continuous fun q : ℝ × (Phase × Phase) => bi_Gk μ Kc Pk q.1 q.2.1 q.2.2 := by
  have hT := bi_transpose_cont hKc
  have h1 : Continuous fun q : ℝ × (Phase × Phase) =>
      kernelComposition μ (transposedKernel (Kc q.1)) (Pk q.1) q.2.1 q.2.2 :=
    bi_comp_cont (G := fun u => transposedKernel (Kc u)) (H := Pk) hT
      (fun y z w => by
        show |Kc y w z| ≤ CK
        exact hKb y w z) hPk hPb
  have h2 : Continuous fun q : ℝ × (Phase × Phase) =>
      kernelComposition μ (Pk q.1) (Kc q.1) q.2.1 q.2.2 :=
    bi_comp_cont (G := Pk) (H := Kc) hPk hPb hKc hKb
  exact ((hKc.add hT).neg.add h1).add h2

lemma bi_Gk_bound {Kc Pk : ℝ → Phase → Phase → ℝ} {CK CP : ℝ}
    (hKb : ∀ r z z', |Kc r z z'| ≤ CK) (hPb : ∀ r z z', |Pk r z z'| ≤ CP)
    (u : ℝ) (z z' : Phase) :
    |bi_Gk μ Kc Pk u z z'| ≤ 2 * CK + CK * CP + CP * CK := by
  have ha := abs_le.mp (hKb u z z')
  have hb := abs_le.mp (hKb u z' z)
  have h1 := abs_le.mp (bi_int_bound (μ := μ) (G := transposedKernel (Kc u)) (H := Pk u)
    (CG := CK) (CH := CP) (fun z w => hKb u w z) (fun w z' => hPb u w z') z z')
  have h2 := abs_le.mp (bi_int_bound (μ := μ) (G := Pk u) (H := Kc u)
    (CG := CP) (CH := CK) (fun z w => hPb u z w) (fun w z' => hKb u w z') z z')
  unfold bi_Gk
  refine abs_le.mpr ⟨?_, ?_⟩ <;> unfold transposedKernel at * <;> unfold kernelComposition at * <;>
    linarith [ha.1, ha.2, hb.1, hb.2, h1.1, h1.2, h2.1, h2.2]

lemma bi_comp1_cont {Kc Pk : ℝ → Phase → Phase → ℝ} {CK CP : ℝ}
    (hKc : Continuous fun q : ℝ × (Phase × Phase) => Kc q.1 q.2.1 q.2.2)
    (hKb : ∀ r z z', |Kc r z z'| ≤ CK)
    (hPk : Continuous fun q : ℝ × (Phase × Phase) => Pk q.1 q.2.1 q.2.2)
    (hPb : ∀ r z z', |Pk r z z'| ≤ CP) :
    Continuous fun q : ℝ × (Phase × Phase) =>
      kernelComposition μ (transposedKernel (Kc q.1)) (Pk q.1) q.2.1 q.2.2 :=
  bi_comp_cont (G := fun u => transposedKernel (Kc u)) (H := Pk) (bi_transpose_cont hKc)
    (fun y z w => by
      show |Kc y w z| ≤ CK
      exact hKb y w z) hPk hPb

lemma bi_comp2_cont {Kc Pk : ℝ → Phase → Phase → ℝ} {CK CP : ℝ}
    (hKc : Continuous fun q : ℝ × (Phase × Phase) => Kc q.1 q.2.1 q.2.2)
    (hKb : ∀ r z z', |Kc r z z'| ≤ CK)
    (hPk : Continuous fun q : ℝ × (Phase × Phase) => Pk q.1 q.2.1 q.2.2)
    (hPb : ∀ r z z', |Pk r z z'| ≤ CP) :
    Continuous fun q : ℝ × (Phase × Phase) =>
      kernelComposition μ (Pk q.1) (Kc q.1) q.2.1 q.2.2 :=
  bi_comp_cont (G := Pk) (H := Kc) hPk hPb hKc hKb

/-- Representation of the integrand `bi_Gop` by the kernel `bi_Gk` at a fixed time. -/
lemma bi_Gk_rep {Tx Pc : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} {Kc Pk : ℝ → Phase → Phase → ℝ}
    {CK CP : ℝ}
    (hKc : Continuous fun q : ℝ × (Phase × Phase) => Kc q.1 q.2.1 q.2.2)
    (hKb : ∀ r z z', |Kc r z z'| ≤ CK)
    (hPk : Continuous fun q : ℝ × (Phase × Phase) => Pk q.1 q.2.1 q.2.2)
    (hPb : ∀ r z z', |Pk r z z'| ≤ CP) (u : ℝ)
    (hKr : RepresentsIntegralOperator (Kc u) (Tx u))
    (hPr : RepresentsIntegralOperator (Pk u) (Pc u)) :
    RepresentsIntegralOperator (bi_Gk μ Kc Pk u) (bi_Gop Tx Pc u) := by
  have hKu : Continuous fun p : Phase × Phase => Kc u p.1 p.2 := bi_slice hKc u
  have hTu : Continuous fun p : Phase × Phase => transposedKernel (Kc u) p.1 p.2 :=
    bi_slice (F := fun v z z' => transposedKernel (Kc v) z z') (bi_transpose_cont hKc) u
  have hPu : Continuous fun p : Phase × Phase => Pk u p.1 p.2 := bi_slice hPk u
  have hKb' : ∀ z z', |Kc u z z'| ≤ CK := hKb u
  have hTb : ∀ z z', |transposedKernel (Kc u) z z'| ≤ CK := fun z z' => hKb u z' z
  have hPb' : ∀ z z', |Pk u z z'| ≤ CP := hPb u
  have hrT : RepresentsIntegralOperator (transposedKernel (Kc u)) ((Tx u)†) :=
    bt_rep_adj hKu hKb' hKr
  have hS : RepresentsIntegralOperator (fun z z' => Kc u z z' + transposedKernel (Kc u) z z')
      (Tx u + (Tx u)†) :=
    bq_rep_add hKu hKb' hTu hTb hKr hrT
  have hN := bi_rep_neg hS
  have hC1 : RepresentsIntegralOperator (kernelComposition μ (transposedKernel (Kc u)) (Pk u))
      ((Tx u)† * Pc u) :=
    bq_rep_comp hTu hTb hPu hPb' hrT hPr
  have hC2 : RepresentsIntegralOperator (kernelComposition μ (Pk u) (Kc u)) (Pc u * Tx u) :=
    bq_rep_comp hPu hPb' hKu hKb' hPr hKr
  have hcA : Continuous fun p : Phase × Phase =>
      -(Kc u p.1 p.2 + transposedKernel (Kc u) p.1 p.2) := (hKu.add hTu).neg
  have hbA : ∀ z z', |-(Kc u z z' + transposedKernel (Kc u) z z')| ≤ CK + CK := fun z z' => by
    rw [abs_neg]
    exact (abs_add_le _ _).trans (add_le_add (hKb u z z') (hTb z z'))
  have hcC1u : Continuous fun p : Phase × Phase =>
      kernelComposition μ (transposedKernel (Kc u)) (Pk u) p.1 p.2 :=
    bi_slice (F := fun v z z' => kernelComposition μ (transposedKernel (Kc v)) (Pk v) z z')
      (bi_comp1_cont hKc hKb hPk hPb) u
  have hbC1 : ∀ z z', |kernelComposition μ (transposedKernel (Kc u)) (Pk u) z z'| ≤ CK * CP :=
    fun z z' => bi_int_bound (μ := μ) (G := transposedKernel (Kc u)) (H := Pk u)
      (CG := CK) (CH := CP) (fun z w => hKb u w z) (fun w z' => hPb u w z') z z'
  have hcC2u : Continuous fun p : Phase × Phase =>
      kernelComposition μ (Pk u) (Kc u) p.1 p.2 :=
    bi_slice (F := fun v z z' => kernelComposition μ (Pk v) (Kc v) z z')
      (bi_comp2_cont hKc hKb hPk hPb) u
  have hbC2 : ∀ z z', |kernelComposition μ (Pk u) (Kc u) z z'| ≤ CP * CK :=
    fun z z' => bi_int_bound (μ := μ) (G := Pk u) (H := Kc u) (CG := CP) (CH := CK)
      (fun z w => hPb u z w) (fun w z' => hKb u w z') z z'
  have hA1 := bq_rep_add (P := fun z z' => -(Kc u z z' + transposedKernel (Kc u) z z'))
    (Q := kernelComposition μ (transposedKernel (Kc u)) (Pk u)) hcA hbA hcC1u hbC1 hN hC1
  have hA2 := bq_rep_add (P := fun z z' => -(Kc u z z' + transposedKernel (Kc u) z z') +
      kernelComposition μ (transposedKernel (Kc u)) (Pk u) z z')
    (Q := kernelComposition μ (Pk u) (Kc u)) (hcA.add hcC1u)
    (fun z z' => (abs_add_le _ _).trans (add_le_add (hbA z z') (hbC1 z z')))
    hcC2u hbC2 hA1 hC2
  exact hA2

omit [IsProbabilityMeasure μ] in
/-- Continuity of the operator integrand in the time variable. -/
lemma bi_Gop_cont {Tx Pc : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tx)
    (hPc : Continuous Pc) : Continuous (bi_Gop Tx Pc) := by
  have hTa : Continuous fun u => (Tx u)† :=
    ContinuousLinearMap.adjoint.isometry.continuous.comp hTc
  unfold bi_Gop
  exact ((hTc.add hTa).neg.add (hTa.mul hPc)).add (hPc.mul hTc)

/-- **Core initial-time identity.** For represented families `Kc` (generator kernels) and `Pk`
(kernels of the backward kernel), with `Pc u` the operator represented by `Pk u` and equal to
`bi_Pg Tx t u` on `[a,b]`, the difference `Pk s' - Pk s` is the integral of `bi_Gk`. -/
theorem bi_core [MeasureTheory.Measure.IsOpenPosMeasure μ] {a b t : ℝ}
    {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tx) {M : ℝ} (hTM : ∀ r, ‖Tx r‖ ≤ M)
    {Kc Pk : ℝ → Phase → Phase → ℝ} {CK CP : ℝ}
    (hKc : Continuous fun q : ℝ × (Phase × Phase) => Kc q.1 q.2.1 q.2.2)
    (hKb : ∀ r z z', |Kc r z z'| ≤ CK)
    (hKrep : ∀ r, RepresentsIntegralOperator (Kc r) (Tx r))
    (hPk : Continuous fun q : ℝ × (Phase × Phase) => Pk q.1 q.2.1 q.2.2)
    (hPb : ∀ r z z', |Pk r z z'| ≤ CP)
    {Pc : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hPcc : Continuous Pc)
    (hPrep : ∀ r, RepresentsIntegralOperator (Pk r) (Pc r))
    (hPcI : ∀ r ∈ Icc a b, Pc r = bi_Pg Tx t r)
    {s s' : ℝ} (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) (z z' : Phase) :
    Pk s' z z' - Pk s z z' = ∫ u in s..s', bi_Gk μ Kc Pk u z z' := by
  have hPgd : ∀ u, HasDerivAt (bi_Pg Tx t) (bi_Gop Tx (bi_Pg Tx t) u) u :=
    fun u => bi_P_hasDerivAt hTc hTM t u
  have hPgc : Continuous (bi_Pg Tx t) := by
    have hV : Continuous fun u => pr_U Tx t u :=
      (kp_pr_U_cont hTc hTM).comp (continuous_const.prodMk continuous_id)
    have hA : Continuous fun u => (pr_U Tx t u)† :=
      ContinuousLinearMap.adjoint.isometry.continuous.comp hV
    unfold bi_Pg
    exact continuous_const.sub (hA.mul hV)
  have hGc : Continuous (bi_Gop Tx (bi_Pg Tx t)) := bi_Gop_cont hTc hPgc
  have hFTC : ∫ u in s..s', bi_Gop Tx (bi_Pg Tx t) u = bi_Pg Tx t s' - bi_Pg Tx t s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hPgd u)
      (hGc.intervalIntegrable s s')
  have hop : Pc s' - Pc s = ∫ u in s..s', bi_Gop Tx Pc u := by
    rw [hPcI s' hs', hPcI s hs, ← hFTC]
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    have hu' := hPcI u (Set.uIcc_subset_Icc hs hs' hu)
    unfold bi_Gop
    rw [hu']
  have hK1 : Continuous fun p : Phase × Phase => Pk s' p.1 p.2 - Pk s p.1 p.2 :=
    (bi_slice hPk s').sub (bi_slice hPk s)
  have hB1 : ∃ C : ℝ, ∀ z z', |Pk s' z z' - Pk s z z'| ≤ C :=
    ⟨CP + CP, fun z z' => (abs_sub _ _).trans (add_le_add (hPb s' z z') (hPb s z z'))⟩
  have hGkc := bi_Gk_cont (μ := μ) hKc hKb hPk hPb
  have hGb : ∃ C : ℝ, ∀ u z z', |bi_Gk μ Kc Pk u z z'| ≤ C :=
    ⟨2 * CK + CK * CP + CP * CK, fun u z z' => bi_Gk_bound (μ := μ) hKb hPb u z z'⟩
  obtain ⟨CG, hCG⟩ := hGb
  have hint := bt_rep_interval_all (μ := μ) (K := fun u z z' => bi_Gk μ Kc Pk u z z')
    (Op := bi_Gop Tx Pc) hGkc (C := CG) hCG (bi_Gop_cont hTc hPcc)
    (fun u => bi_Gk_rep hKc hKb hPk hPb u (hKrep u) (hPrep u)) s s'
  have hR1 : RepresentsIntegralOperator (fun z z' => Pk s' z z' - Pk s z z')
      (Pc s' - Pc s) :=
    bi_rep_sub (bi_slice hPk s') (hPb s') (bi_slice hPk s) (hPb s) (hPrep s') (hPrep s)
  rw [hop] at hR1
  have hK2 : Continuous fun p : Phase × Phase => ∫ u in s..s', bi_Gk μ Kc Pk u p.1 p.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : Phase × Phase) (u : ℝ) => bi_Gk μ Kc Pk u x.1 x.2)
      (hGkc.comp (by fun_prop : Continuous fun q : (Phase × Phase) × ℝ => (q.2, q.1.1, q.1.2)))
      s s'
  have hB2 : ∃ C : ℝ, ∀ z z', |∫ u in s..s', bi_Gk μ Kc Pk u z z'| ≤ C := by
    refine ⟨CG * |s' - s|, fun z z' => ?_⟩
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s') (C := CG)
      (f := fun u => bi_Gk μ Kc Pk u z z') (fun u _ => by
        rw [Real.norm_eq_abs]; exact hCG u z z')
    rwa [Real.norm_eq_abs] at h2
  exact bq_unique hK1 hK2 hB1 hB2 hR1 hint z z'

end Core

end RieszChaos.Proofs
