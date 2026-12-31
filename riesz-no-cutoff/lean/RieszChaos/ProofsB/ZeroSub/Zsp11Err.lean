module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Bridge
public import RieszChaos.ProofsB.ZeroSub.Zsp11ErrF
public import RieszChaos.ProofsB.ZeroSub.Zsp11Marg

/-! # zsp_11_err: the static error bound for `beErr` (crude route)

`beErr = (N²)⁻¹ (A1 + A2) + I0 + N⁻¹ A3`, with the pair term `A1`, triple term `A2` and cross
term `A3`, and the constant `I0`. Each piece is bounded by `W N^(-2)` in `L¹` (ErrC, ErrD, ErrE,
ErrF), and the pair/triple sums are controlled by `zsp11_pair_L1`/`zsp11_triple_L1`. -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal

namespace RieszChaos.ProofsB

theorem zsp11e_abs_comb (a b x y k z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a * (x + y) + k + b * z| ≤ a * (|x| + |y|) + |k| + b * |z| := by
  have h1 := abs_add_le (a * (x + y) + k) (b * z)
  have h2 := abs_add_le (a * (x + y)) k
  have h3 : |a * (x + y)| = a * |x + y| := by rw [abs_mul, abs_of_nonneg ha]
  have h4 : |b * z| = b * |z| := by rw [abs_mul, abs_of_nonneg hb]
  have h5 : a * |x + y| ≤ a * (|x| + |y|) := mul_le_mul_of_nonneg_left (abs_add_le x y) ha
  linarith

theorem zsp11e_m1_meas {α : ℝ} {E : Pos → Pos} {Q : Phase → Phase → ℝ}
    (hQc : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) (hEm : Measurable E) :
    Measurable (fun p : Phase × Phase => zsp11e_m1 α E Q p.1 p.2) := by
  unfold zsp11e_m1
  have hKm : Measurable (fun u : Pos => RieszChaos.rieszKernel α u) :=
    RieszChaos.Proofs.pr_rieszKernel_measurable α
  have hx : Measurable (fun p : Phase × Phase => p.1.1) := measurable_fst.comp measurable_fst
  have hy : Measurable (fun p : Phase × Phase => p.2.1) := measurable_fst.comp measurable_snd
  exact Measurable.inner (be_beG_measurable hQc)
    ((hKm.comp (hx.sub hy)).sub ((hEm.comp hx).const_smul (2 : ℝ)))

theorem zsp11e_m2_meas {α : ℝ} {E : Pos → Pos} {Q : Phase → Phase → ℝ}
    (hQc : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) (hEm : Measurable E) :
    Measurable (fun q : Phase × (Phase × Phase) => zsp11e_m2 α E Q q.1 q.2.1 q.2.2) := by
  unfold zsp11e_m2
  have hKm : Measurable (fun u : Pos => RieszChaos.rieszKernel α u) :=
    RieszChaos.Proofs.pr_rieszKernel_measurable α
  have hx : Measurable (fun q : Phase × (Phase × Phase) => q.1.1) :=
    measurable_fst.comp measurable_fst
  have hz : Measurable (fun q : Phase × (Phase × Phase) => q.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hbq : Measurable (fun q : Phase × (Phase × Phase) => beG Q q.1 q.2.1) :=
    (be_beG_measurable hQc).comp (Measurable.prodMk measurable_fst (measurable_fst.comp measurable_snd))
  exact Measurable.inner hbq ((hKm.comp (hx.sub hz)).sub (hEm.comp hx))

/-- **zsp_11_err.** The static error functional `beErr` is integrable, and its `L¹` norm under the
product law is `≤ C W N^(-1/16)`, for the weight `h = zsp11e_h`. -/
theorem zsp11_err {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ maxSubcriticalAlpha) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f) (hb : ZspBasic D F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ s ∈ processTimeInterval T,
      ∀ Q : Phase → Phase → ℝ, ∀ W : ℝ, 0 ≤ W → ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) →
      (∀ z z', |Q z z'| ≤ W * zsp11e_h (F N s) N z z' ∧
        ‖beG Q z z'‖ ≤ W * zsp11e_h (F N s) N z z') →
      Integrable (beErr α (F N) s Q N) (productLaw (F N) s N) ∧
      ∫ z, |beErr α (F N) s Q N z| ∂(productLaw (F N) s N) ≤ C * W * (N : ℝ) ^ (-(1 / 16 : ℝ)) := by
  have hS : Zsp11Setting α F (processTimeInterval T) := zsp11_setting H hb
  have hα0 : 0 < α := by linarith
  have hα3 : α < 3 := lt_of_le_of_lt hα2 (by unfold maxSubcriticalAlpha; norm_num)
  obtain ⟨A1, hA1, hm1⟩ := zsp11e_m1_bound hS hα0 hα3
  obtain ⟨A2, hA2, hm2⟩ := zsp11e_m2_bound hS hα0 hα3
  obtain ⟨A3, hA3, hm3⟩ := zsp11e_m3_bound hS hα0 hα3
  obtain ⟨A0, hA0, hI0⟩ := zsp11e_I0_bound hS hα0 hα3
  refine ⟨A0 + A1 + A2 + A3, by linarith, fun N hN s hs Q W hW hQc hQ => ?_⟩
  have hN1 : 1 ≤ N := by omega
  haveI : IsProbabilityMeasure (vlasovMeasure (F N) s) := hS.prob N hN1 s hs
  obtain ⟨hI1, hb1⟩ := hm1 N hN s hs Q W hW hQc hQ
  obtain ⟨hI2, hb2⟩ := hm2 N hN s hs Q W hW hQc hQ
  obtain ⟨hI3, hb3⟩ := hm3 N hN s hs Q W hW hQc hQ
  obtain ⟨hI0', hb0⟩ := hI0 N hN s hs Q W hW hQc hQ
  have hEm : Measurable (rieszField α (F N) s) := hS.field_meas N hN1 s hs
  have hKm : Measurable (fun u : Pos => RieszChaos.rieszKernel α u) :=
    RieszChaos.Proofs.pr_rieszKernel_measurable α
  have hx : Measurable (fun p : Phase × Phase => p.1.1) := measurable_fst.comp measurable_fst
  have hy : Measurable (fun p : Phase × Phase => p.2.1) := measurable_fst.comp measurable_snd
  have hLm : Measurable (fun p : Phase × Phase => linearisedKernel α (F N) s p.1 p.2) := by
    unfold linearisedKernel linearisedForceKernel
    exact Measurable.inner ((hS.score_meas N hN1 s hs).comp measurable_fst)
      ((hKm.comp (hx.sub hy)).sub (hEm.comp hx))
  have hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2) := hQc.continuous.measurable
  have hm1m := zsp11e_m1_meas (α := α) (E := rieszField α (F N) s) hQc hEm
  have hm2m := zsp11e_m2_meas (α := α) (E := rieszField α (F N) s) hQc hEm
  have hm3m := zsp11e_m3_meas (ν := vlasovMeasure (F N) s) α (F N) s Q hQm hLm
  have hL : productLaw (F N) s N = Measure.pi (fun _ : Fin N => vlasovMeasure (F N) s) := rfl
  rw [hL]
  set μ := vlasovMeasure (F N) s with hμ
  set E := rieszField α (F N) s with hE
  set I0c : ℝ := ∫ p : Phase × Phase, Q p.1 p.2 * linearisedKernel α (F N) s p.1 p.2 ∂(μ.prod μ)
    with hI0c
  have hdec : beErr α (F N) s Q N = fun Z =>
      ((N : ℝ) ^ 2)⁻¹ * ((∑ i : Fin N, ∑ j : Fin N,
          if i ≠ j then zsp11e_m1 α E Q (Z i) (Z j) else 0)
        + ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then zsp11e_m2 α E Q (Z i) (Z j) (Z k) else 0)
      + I0c + (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin N,
          if j ≠ k then zsp11e_m3 α (F N) s Q (Z j) (Z k) else 0 := by
    funext Z
    unfold beErr zsp11e_m1 zsp11e_m2 zsp11e_m3
    rfl
  have hS1 : Integrable (fun Z : Fin N → Phase => ∑ i : Fin N, ∑ j : Fin N,
      if i ≠ j then zsp11e_m1 α E Q (Z i) (Z j) else 0) (Measure.pi fun _ : Fin N => μ) :=
    zsp11e_pair_int (μ := μ) (N := N) (fun z z' => zsp11e_m1 α E Q z z') hm1m hI1
  have hS2 : Integrable (fun Z : Fin N → Phase => ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then zsp11e_m2 α E Q (Z i) (Z j) (Z k) else 0)
      (Measure.pi fun _ : Fin N => μ) :=
    zsp11e_triple_int (μ := μ) (N := N) (fun z r => zsp11e_m2 α E Q z r.1 r.2) hm2m hI2
  have hS3 : Integrable (fun Z : Fin N → Phase => ∑ j : Fin N, ∑ k : Fin N,
      if j ≠ k then zsp11e_m3 α (F N) s Q (Z j) (Z k) else 0) (Measure.pi fun _ : Fin N => μ) :=
    zsp11e_pair_int (μ := μ) (N := N) (fun z z' => zsp11e_m3 α (F N) s Q z z') hm3m hI3
  have hint : Integrable (beErr α (F N) s Q N) (Measure.pi fun _ : Fin N => μ) := by
    rw [hdec]
    exact (((((hS1.add hS2).const_mul _).add (integrable_const I0c)).add (hS3.const_mul _)))
  refine ⟨hint, ?_⟩
  set S1 : (Fin N → Phase) → ℝ := fun Z => ∑ i : Fin N, ∑ j : Fin N,
    if i ≠ j then zsp11e_m1 α E Q (Z i) (Z j) else 0 with hS1def
  set S2 : (Fin N → Phase) → ℝ := fun Z => ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
    if i ≠ j ∧ i ≠ k ∧ j ≠ k then zsp11e_m2 α E Q (Z i) (Z j) (Z k) else 0 with hS2def
  set S3 : (Fin N → Phase) → ℝ := fun Z => ∑ j : Fin N, ∑ k : Fin N,
    if j ≠ k then zsp11e_m3 α (F N) s Q (Z j) (Z k) else 0 with hS3def
  set M1 : ℝ := ∫ p : Phase × Phase, |zsp11e_m1 α E Q p.1 p.2| ∂(μ.prod μ) with hM1
  set M2 : ℝ := ∫ q : Phase × (Phase × Phase), |zsp11e_m2 α E Q q.1 q.2.1 q.2.2|
    ∂(μ.prod (μ.prod μ)) with hM2
  set M3 : ℝ := ∫ p : Phase × Phase, |zsp11e_m3 α (F N) s Q p.1 p.2| ∂(μ.prod μ) with hM3
  set P : ℝ := (N : ℝ) ^ (-(2 : ℝ)) with hP
  set Q' : ℝ := (N : ℝ) ^ (-(1 / 16 : ℝ)) with hQ'
  have hN0 : (0 : ℝ) < N := by positivity
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set a : ℝ := ((N : ℝ) ^ 2)⁻¹ with ha_def
  set b : ℝ := (N : ℝ)⁻¹ with hb_def
  have ha0' : 0 ≤ a := by positivity
  have hb0' : 0 ≤ b := by positivity
  have hpt : ∀ Z : Fin N → Phase, |beErr α (F N) s Q N Z| ≤
      a * (|S1 Z| + |S2 Z|) + |I0c| + b * |S3 Z| := by
    intro Z
    rw [hdec]
    exact zsp11e_abs_comb a b _ _ I0c _ ha0' hb0'
  have hg_int : Integrable (fun Z : Fin N → Phase =>
      a * (|S1 Z| + |S2 Z|) + |I0c| + b * |S3 Z|) (Measure.pi fun _ : Fin N => μ) :=
    (((hS1.abs.add hS2.abs).const_mul a).add (integrable_const _)).add (hS3.abs.const_mul b)
  have gL1 : ∫ Z, |S1 Z| ∂(Measure.pi fun _ : Fin N => μ) ≤ (N : ℝ) ^ 2 * M1 :=
    zsp11_pair_L1 (fun z z' => zsp11e_m1 α E Q z z') hm1m hI1.abs
  have gL2 : ∫ Z, |S2 Z| ∂(Measure.pi fun _ : Fin N => μ) ≤ (N : ℝ) ^ 3 * M2 :=
    zsp11_triple_L1 (fun z r => zsp11e_m2 α E Q z r.1 r.2) hm2m hI2.abs
  have gL3 : ∫ Z, |S3 Z| ∂(Measure.pi fun _ : Fin N => μ) ≤ (N : ℝ) ^ 2 * M3 :=
    zsp11_pair_L1 (fun z z' => zsp11e_m3 α (F N) s Q z z') hm3m hI3.abs
  have hI0abs : |I0c| ≤ A0 * W * P := le_trans (abs_integral_le_integral_abs) hb0
  have e1 : a * ((N : ℝ) ^ 2 * M1) = M1 := by
    rw [ha_def, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have e2 : a * ((N : ℝ) ^ 3 * M2) = (N : ℝ) * M2 := by
    rw [ha_def]; field_simp
  have e3 : b * ((N : ℝ) ^ 2 * M3) = (N : ℝ) * M3 := by
    rw [hb_def]; field_simp
  have hsum : a * (∫ Z, |S1 Z| ∂(Measure.pi fun _ : Fin N => μ) + ∫ Z, |S2 Z| ∂(Measure.pi fun _ : Fin N => μ))
      + |I0c| + b * ∫ Z, |S3 Z| ∂(Measure.pi fun _ : Fin N => μ)
      ≤ M1 + (N : ℝ) * M2 + |I0c| + (N : ℝ) * M3 := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add gL1 gL2) ha0'
    have h2 := mul_le_mul_of_nonneg_left gL3 hb0'
    have e0 : a * ((N : ℝ) ^ 2 * M1 + (N : ℝ) ^ 3 * M2) = M1 + (N : ℝ) * M2 := by
      rw [mul_add, e1, e2]
    have e4 : b * ((N : ℝ) ^ 2 * M3) = (N : ℝ) * M3 := e3
    linarith
  have hNP : (N : ℝ) * P = (N : ℝ)⁻¹ := by
    rw [hP, Real.rpow_neg hN0.le, Real.rpow_two]
    field_simp
  have hPQ : P ≤ Q' := by
    have h1 : P ≤ (N : ℝ)⁻¹ := by
      have hP2 : P = (N : ℝ)⁻¹ * (N : ℝ)⁻¹ := by
        rw [hP, Real.rpow_neg hN0.le, Real.rpow_two]; field_simp
      have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1r
      rw [hP2]
      exact mul_le_of_le_one_right (inv_nonneg.2 hN0.le) hinv
    have h2 : (N : ℝ)⁻¹ ≤ Q' := by
      rw [← Real.rpow_neg_one, hQ']
      exact Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
    exact h1.trans h2
  have hinvQ : (N : ℝ)⁻¹ ≤ Q' := by
    rw [← Real.rpow_neg_one, hQ']
    exact Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
  have F1 : M1 ≤ A1 * W * P := hb1
  have F2 : (N : ℝ) * M2 ≤ A2 * W * (N : ℝ)⁻¹ := by
    calc (N : ℝ) * M2 ≤ (N : ℝ) * (A2 * W * P) := mul_le_mul_of_nonneg_left hb2 hN0.le
      _ = A2 * W * (N : ℝ)⁻¹ := by rw [← hNP]; ring
  have F3 : (N : ℝ) * M3 ≤ A3 * W * (N : ℝ)⁻¹ := by
    calc (N : ℝ) * M3 ≤ (N : ℝ) * (A3 * W * P) := mul_le_mul_of_nonneg_left hb3 hN0.le
      _ = A3 * W * (N : ℝ)⁻¹ := by rw [← hNP]; ring
  have G1 : A1 * W * P ≤ A1 * W * Q' :=
    mul_le_mul_of_nonneg_left hPQ (mul_nonneg hA1 hW)
  have G0 : A0 * W * P ≤ A0 * W * Q' :=
    mul_le_mul_of_nonneg_left hPQ (mul_nonneg hA0 hW)
  have G2 : A2 * W * (N : ℝ)⁻¹ ≤ A2 * W * Q' :=
    mul_le_mul_of_nonneg_left hinvQ (mul_nonneg hA2 hW)
  have G3 : A3 * W * (N : ℝ)⁻¹ ≤ A3 * W * Q' :=
    mul_le_mul_of_nonneg_left hinvQ (mul_nonneg hA3 hW)
  have htot : ∫ Z, |beErr α (F N) s Q N Z| ∂(Measure.pi fun _ : Fin N => μ)
      ≤ ∫ Z, (a * (|S1 Z| + |S2 Z|) + |I0c| + b * |S3 Z|) ∂(Measure.pi fun _ : Fin N => μ) :=
    integral_mono hint.abs hg_int hpt
  have iA : Integrable (fun Z : Fin N → Phase => a * (|S1 Z| + |S2 Z|))
      (Measure.pi fun _ : Fin N => μ) := (hS1.abs.add hS2.abs).const_mul a
  have iB : Integrable (fun _ : Fin N → Phase => |I0c|) (Measure.pi fun _ : Fin N => μ) :=
    integrable_const _
  have iC : Integrable (fun Z : Fin N → Phase => b * |S3 Z|) (Measure.pi fun _ : Fin N => μ) :=
    hS3.abs.const_mul b
  have iAB : Integrable (fun Z : Fin N → Phase => a * (|S1 Z| + |S2 Z|) + |I0c|)
      (Measure.pi fun _ : Fin N => μ) := iA.add iB
  have hsplit : ∫ Z, (a * (|S1 Z| + |S2 Z|) + |I0c| + b * |S3 Z|) ∂(Measure.pi fun _ : Fin N => μ)
      = a * (∫ Z, |S1 Z| ∂(Measure.pi fun _ : Fin N => μ) + ∫ Z, |S2 Z| ∂(Measure.pi fun _ : Fin N => μ))
        + |I0c| + b * ∫ Z, |S3 Z| ∂(Measure.pi fun _ : Fin N => μ) := by
    calc ∫ Z, (a * (|S1 Z| + |S2 Z|) + |I0c| + b * |S3 Z|) ∂(Measure.pi fun _ : Fin N => μ)
        = ∫ Z, (a * (|S1 Z| + |S2 Z|) + |I0c|) ∂(Measure.pi fun _ : Fin N => μ)
          + ∫ Z, b * |S3 Z| ∂(Measure.pi fun _ : Fin N => μ) := integral_add iAB iC
      _ = ∫ Z, a * (|S1 Z| + |S2 Z|) ∂(Measure.pi fun _ : Fin N => μ)
          + ∫ Z, |I0c| ∂(Measure.pi fun _ : Fin N => μ)
          + ∫ Z, b * |S3 Z| ∂(Measure.pi fun _ : Fin N => μ) := by rw [integral_add iA iB]
      _ = a * (∫ Z, |S1 Z| ∂(Measure.pi fun _ : Fin N => μ) + ∫ Z, |S2 Z| ∂(Measure.pi fun _ : Fin N => μ))
          + |I0c| + b * ∫ Z, |S3 Z| ∂(Measure.pi fun _ : Fin N => μ) := by
        rw [integral_const_mul a, integral_add hS1.abs hS2.abs, integral_const_mul b, integral_const]
        simp
  have hfinal : (A0 + A1 + A2 + A3) * W * Q' = A0 * W * Q' + A1 * W * Q' + A2 * W * Q' + A3 * W * Q' := by
    ring
  rw [hfinal]
  linarith

end RieszChaos.ProofsB
