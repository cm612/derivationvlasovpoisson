module

public import RieszChaos.ProofsB.Lead.SplFam
public import RieszChaos.ProofsB.Lead.CovE
public import RieszChaos.ProofsB.Lead.KrnJ
public import RieszChaos.ProofsB.Lead.KrnA
public import RieszChaos.ProofsB.Lead.KrnHS
public import RieszChaos.ProofsB.Lead.LimAbs
public import RieszChaos.ProofsB.Lead.LimJ

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB RieszChaos.LimJ RieszChaos.LimAbs

namespace RieszChaos.LimNorm

/-- `q(t) = t (1 + |log t|)`. -/
noncomputable def qfun (t : ℝ) : ℝ := t * (1 + |Real.log t|)

lemma qfun_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ qfun t := by
  unfold qfun
  positivity

lemma arith_J {L β q K C0 x2 : ℝ} (hx : x2 ≤ 4 * L * β + K * q) (hK : K ≤ C0)
    (hq : 0 ≤ q) (hC0 : 0 ≤ C0) :
    x2 ≤ (4 + C0) * (|L * β| + q) := by
  have h1 : 4 * L * β ≤ 4 * |L * β| := by
    have := le_abs_self (L * β)
    nlinarith
  have h2 : K * q ≤ C0 * q := mul_le_mul_of_nonneg_right hK hq
  have h3 : 0 ≤ |L * β| := abs_nonneg _
  nlinarith [mul_nonneg hC0 h3, mul_nonneg hC0 hq]

lemma sqrt_bound {x S M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) (hS : 0 ≤ S)
    (h : x ^ 2 ≤ M * S) :
    x ≤ Real.sqrt M * Real.sqrt S := by
  have e : x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
  rw [e, ← Real.sqrt_mul hM]
  exact Real.sqrt_le_sqrt h

lemma lim_J_le {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N → ∀ t u : ℝ, 0 ≤ t → t ≤ u → u ≤ limT T0 B →
      |∫ p : Phase × Phase, (∫ r in (0:ℝ)..t, SoftGrad.bSourceKernel χ (softCutoffScale σ N) f D.Φ r p.1 p.2)
          * (∫ r in (0:ℝ)..u, SoftGrad.bSourceKernel χ (softCutoffScale σ N) f D.Φ r p.1 p.2)
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
        - 4 * softLogScale σ N * softBeta f t| ≤ K * qfun t := by
  obtain ⟨K, hK0, hK⟩ := LimJ.lim_J h D
  refine ⟨K, hK0, fun N hN t u ht0 htu hu => ?_⟩
  rcases ht0.eq_or_lt with h0 | hpos
  · subst h0
    simp [softBeta, qfun]
  · have hk := hK N hN t u hpos htu hu
    unfold qfun
    calc _ ≤ K * t * (1 + |Real.log t|) := hk
      _ = K * (t * (1 + |Real.log t|)) := by ring

theorem jnorm_sq_eq {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    ∃ hJ : IsHilbertSchmidt (famJ (D.ops.Td N) t),
      hsNorm _ hJ ^ 2 = ∫ p : Phase × Phase,
        (∫ r in (0:ℝ)..t, SoftGrad.bSourceKernel χ (softCutoffScale σ N) f D.Φ r p.1 p.2) ^ 2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  obtain ⟨hrep, hmem, hIS⟩ := krn_J_rep D hN ht
  exact ⟨hIS, krn_hsNorm_sq_eq hmem hrep hIS⟩

theorem jinner_eq {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {t u : ℝ}
    (ht : t ∈ softTimeInterval T0) (hu : u ∈ softTimeInterval T0) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    hsInner b (famJ (D.ops.Td N) t) (famJ (D.ops.Td N) u) =
      ∫ p : Phase × Phase,
        (∫ r in (0:ℝ)..t, SoftGrad.bSourceKernel χ (softCutoffScale σ N) f D.Φ r p.1 p.2) *
        (∫ r in (0:ℝ)..u, SoftGrad.bSourceKernel χ (softCutoffScale σ N) f D.Φ r p.1 p.2)
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  obtain ⟨hrt, hmt, hIt⟩ := krn_J_rep D hN ht
  obtain ⟨hru, hmu, hIu⟩ := krn_J_rep D hN hu
  exact krn_hsInner_eq hmt hmu hrt hru b hIt hIu

theorem ainner_eq {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {t u : ℝ}
    (ht : t ∈ softTimeInterval T0) (hu : u ∈ softTimeInterval T0) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    hsInner b (famA (fun s => D.ops.Ud N s 0) t) (famA (fun s => D.ops.Ud N s 0) u) =
      ∫ p : Phase × Phase, D.ops.Pkernel N 0 t p.1 p.2 * D.ops.Pkernel N 0 u p.1 p.2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  obtain ⟨eA, rA, mA, IA⟩ := krn_A D hN ht
  obtain ⟨eU, rU, mU, IU⟩ := krn_A D hN hu
  have hK1 : IsHilbertSchmidtKernel (vlasovMeasure f 0)
      (fun z z' => - D.ops.Pkernel N 0 t z z') := mA.neg
  have hK2 : IsHilbertSchmidtKernel (vlasovMeasure f 0)
      (fun z z' => - D.ops.Pkernel N 0 u z z') := mU.neg
  rw [eA, eU, krn_hsInner_eq hK1 hK2 rA rU b IA IU]
  simp only [neg_mul_neg]

/-- Part (1) of the norm bounds, with an explicit constant. -/
theorem lim_norm_bound {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      (∀ t : ℝ, 0 ≤ t → t ≤ limT T0 B →
        ∃ hE : IsHilbertSchmidt (famA (fun s => D.ops.Ud N s 0) t + famJ (D.ops.Td N) t),
          hsNorm _ hE ≤ C * t ^ 2) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ limT T0 B →
        ∃ hJ : IsHilbertSchmidt (famJ (D.ops.Td N) t),
          hsNorm _ hJ ^ 2 ≤ 4 * softLogScale σ N * softBeta f t + C * qfun t) ∧
      (∀ t u : ℝ, 0 ≤ t → t ≤ u → u ≤ limT T0 B →
        |∫ p : Phase × Phase, D.ops.Pkernel N 0 t p.1 p.2 * D.ops.Pkernel N 0 u p.1 p.2
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
          - 4 * softLogScale σ N * softBeta f t|
        ≤ C * (qfun t + t ^ 2 * Real.sqrt (|softLogScale σ N * softBeta f u| + qfun u)
            + u ^ 2 * Real.sqrt (|softLogScale σ N * softBeta f t| + qfun t) + t ^ 2 * u ^ 2)) := by
  obtain ⟨K, hK0, hKle⟩ := lim_J_le h D
  obtain ⟨M, C1, κ, hM1, hC1, hκ, hδ⟩ := lead_family D
  obtain ⟨Kf, hKf0, hLF⟩ := hδ 1 one_pos le_rfl
  have hσ : 0 < σ := D.base.hσ0
  have hT0 : 0 < T0 := D.base.hT0
  -- constants
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, C0 = 3 * M ^ 2 + K + (3 * M ^ 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (4 + C0) := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = C0 + 3 * M ^ 2 * s := ⟨_, rfl⟩
  have hM2 : 0 ≤ 3 * M ^ 2 := by positivity
  have hC0nn : 0 ≤ C0 := by rw [hC0]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hCnn : 0 ≤ C := by rw [hCdef]; have := mul_nonneg hM2 hs0; linarith
  have hKC0 : K ≤ C0 := by rw [hC0]; nlinarith [sq_nonneg (3 * M ^ 2)]
  have hEC0 : 3 * M ^ 2 ≤ C0 := by rw [hC0]; nlinarith [sq_nonneg (3 * M ^ 2)]
  have hEsC : 3 * M ^ 2 * s ≤ C := by rw [hCdef]; linarith
  have hE2C : (3 * M ^ 2) ^ 2 ≤ C := by
    have : (3 * M ^ 2) ^ 2 ≤ C0 := by rw [hC0]; nlinarith [hK0]
    rw [hCdef]; nlinarith [mul_nonneg hM2 hs0]
  have hKC : K ≤ C := by rw [hCdef]; nlinarith [mul_nonneg hM2 hs0, sq_nonneg (3 * M ^ 2)]
  have hmemT : ∀ t : ℝ, 0 ≤ t → t ≤ limT T0 B → t ∈ softTimeInterval T0 :=
    fun t ht0 ht => ⟨ht0, ht.trans (limT_le_T0 T0 B)⟩
  refine ⟨C, hCnn, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hd1 : softCutoffScale σ N ≤ 1 := krn_softCutoffScale_le_one hσ hN1
  have hLFN := hLF N hN1 hd1
  -- (i)
  have hEb0 : ∀ t : ℝ, 0 ≤ t → t ≤ limT T0 B →
      ∃ hE : IsHilbertSchmidt (famA (fun s => D.ops.Ud N s 0) t + famJ (D.ops.Td N) t),
        hsNorm _ hE ≤ 3 * M ^ 2 * t ^ 2 := by
    intro t ht0 ht
    exact cov_E_hs hLFN ht0 (ht.trans (limT_le_T0 T0 B))
  have hEb : ∀ t : ℝ, 0 ≤ t → t ≤ limT T0 B →
      ∃ hE : IsHilbertSchmidt (famA (fun s => D.ops.Ud N s 0) t + famJ (D.ops.Td N) t),
        hsNorm _ hE ≤ C * t ^ 2 := by
    intro t ht0 ht
    obtain ⟨hE, hb⟩ := hEb0 t ht0 ht
    refine ⟨hE, hb.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_trans (by nlinarith [hK0]) (le_refl _)) (sq_nonneg t)
  -- (ii)
  have hJb : ∀ t : ℝ, 0 ≤ t → t ≤ limT T0 B →
      ∃ hJ : IsHilbertSchmidt (famJ (D.ops.Td N) t),
        hsNorm _ hJ ^ 2 ≤ 4 * softLogScale σ N * softBeta f t + K * qfun t := by
    intro t ht0 ht
    obtain ⟨hJ, hsq⟩ := jnorm_sq_eq D hN1 (hmemT t ht0 ht)
    refine ⟨hJ, ?_⟩
    rw [hsq]
    have hk := hKle N hN t t ht0 le_rfl ht
    have hk' := (abs_le.mp hk).2
    simp only [pow_two]
    linarith
  have hJ2 : ∀ t : ℝ, 0 ≤ t → t ≤ limT T0 B →
      ∃ hJ : IsHilbertSchmidt (famJ (D.ops.Td N) t),
        hsNorm _ hJ ≤ s * Real.sqrt (|softLogScale σ N * softBeta f t| + qfun t) := by
    intro t ht0 ht
    obtain ⟨hJ, hb⟩ := hJb t ht0 ht
    refine ⟨hJ, ?_⟩
    have hq := qfun_nonneg ht0
    have hA := arith_J hb hKC0 hq hC0nn
    have hS : 0 ≤ |softLogScale σ N * softBeta f t| + qfun t := by positivity
    have := sqrt_bound (hsNorm_nonneg _ hJ) (by linarith) hS hA
    rw [hs]
    exact this
  refine ⟨?_, ?_, ?_⟩
  · intro t ht0 ht
    obtain ⟨hE, hb⟩ := hEb t ht0 ht
    exact ⟨hE, hb⟩
  · intro t ht0 ht
    obtain ⟨hJ, hb⟩ := hJb t ht0 ht
    refine ⟨hJ, hb.trans ?_⟩
    have : K * qfun t ≤ C * qfun t := mul_le_mul_of_nonneg_right hKC (qfun_nonneg ht0)
    linarith
  · intro t u ht0 htu hu
    have ht : t ≤ limT T0 B := htu.trans hu
    have htm : t ∈ softTimeInterval T0 := hmemT t ht0 ht
    have hum : u ∈ softTimeInterval T0 := hmemT u (ht0.trans htu) hu
    obtain ⟨w, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := Lp ℝ 2 (vlasovMeasure f 0))
    obtain ⟨hEa, hEab⟩ := hEb0 t ht0 ht
    obtain ⟨hEu, hEub⟩ := hEb0 u (ht0.trans htu) hu
    obtain ⟨hJt, hJtb⟩ := hJ2 t ht0 ht
    obtain ⟨hJu, hJub⟩ := hJ2 u (ht0.trans htu) hu
    have hAt : famA (fun s => D.ops.Ud N s 0) t
        = -famJ (D.ops.Td N) t + (famA (fun s => D.ops.Ud N s 0) t + famJ (D.ops.Td N) t) := by
      abel
    have hAu : famA (fun s => D.ops.Ud N s 0) u
        = -famJ (D.ops.Td N) u + (famA (fun s => D.ops.Ud N s 0) u + famJ (D.ops.Td N) u) := by
      abel
    have hpert := lim_inner_perturb b hJt hEa hJu hEu hAt hAu
    rw [ainner_eq D hN1 htm hum b, jinner_eq D hN1 htm hum b] at hpert
    have hk := hKle N hN t u ht0 htu hu
    have hsplit := abs_sub_le
      (∫ p : Phase × Phase, D.ops.Pkernel N 0 t p.1 p.2 * D.ops.Pkernel N 0 u p.1 p.2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      (∫ p : Phase × Phase,
        (∫ r in (0:ℝ)..t, SoftGrad.bSourceKernel χ (softCutoffScale σ N) f D.Φ r p.1 p.2) *
        (∫ r in (0:ℝ)..u, SoftGrad.bSourceKernel χ (softCutoffScale σ N) f D.Φ r p.1 p.2)
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      (4 * softLogScale σ N * softBeta f t)
    have hSt : 0 ≤ |softLogScale σ N * softBeta f t| + qfun t :=
      add_nonneg (abs_nonneg _) (qfun_nonneg ht0)
    have hSu : 0 ≤ |softLogScale σ N * softBeta f u| + qfun u :=
      add_nonneg (abs_nonneg _) (qfun_nonneg (ht0.trans htu))
    have P1 : hsNorm _ hEa * hsNorm _ hJu ≤ C * (t ^ 2 * Real.sqrt (|softLogScale σ N * softBeta f u| + qfun u)) := by
      calc hsNorm _ hEa * hsNorm _ hJu
          ≤ (3 * M ^ 2 * t ^ 2) * (s * Real.sqrt (|softLogScale σ N * softBeta f u| + qfun u)) :=
            mul_le_mul hEab hJub (hsNorm_nonneg _ hJu) (by positivity)
        _ = (3 * M ^ 2 * s) * (t ^ 2 * Real.sqrt (|softLogScale σ N * softBeta f u| + qfun u)) := by ring
        _ ≤ C * (t ^ 2 * Real.sqrt (|softLogScale σ N * softBeta f u| + qfun u)) :=
            mul_le_mul_of_nonneg_right hEsC (by positivity)
    have P2 : hsNorm _ hJt * hsNorm _ hEu ≤ C * (u ^ 2 * Real.sqrt (|softLogScale σ N * softBeta f t| + qfun t)) := by
      calc hsNorm _ hJt * hsNorm _ hEu
          ≤ (s * Real.sqrt (|softLogScale σ N * softBeta f t| + qfun t)) * (3 * M ^ 2 * u ^ 2) :=
            mul_le_mul hJtb hEub (hsNorm_nonneg _ hEu) (by positivity)
        _ = (3 * M ^ 2 * s) * (u ^ 2 * Real.sqrt (|softLogScale σ N * softBeta f t| + qfun t)) := by ring
        _ ≤ C * (u ^ 2 * Real.sqrt (|softLogScale σ N * softBeta f t| + qfun t)) :=
            mul_le_mul_of_nonneg_right hEsC (by positivity)
    have P3 : hsNorm _ hEa * hsNorm _ hEu ≤ C * (t ^ 2 * u ^ 2) := by
      calc hsNorm _ hEa * hsNorm _ hEu
          ≤ (3 * M ^ 2 * t ^ 2) * (3 * M ^ 2 * u ^ 2) :=
            mul_le_mul hEab hEub (hsNorm_nonneg _ hEu) (by positivity)
        _ = (3 * M ^ 2) ^ 2 * (t ^ 2 * u ^ 2) := by ring
        _ ≤ C * (t ^ 2 * u ^ 2) := mul_le_mul_of_nonneg_right hE2C (by positivity)
    have P4 : K * qfun t ≤ C * qfun t := mul_le_mul_of_nonneg_right hKC (qfun_nonneg ht0)
    have expand : C * (qfun t + t ^ 2 * Real.sqrt (|softLogScale σ N * softBeta f u| + qfun u)
        + u ^ 2 * Real.sqrt (|softLogScale σ N * softBeta f t| + qfun t) + t ^ 2 * u ^ 2)
        = C * qfun t + C * (t ^ 2 * Real.sqrt (|softLogScale σ N * softBeta f u| + qfun u))
          + C * (u ^ 2 * Real.sqrt (|softLogScale σ N * softBeta f t| + qfun t))
          + C * (t ^ 2 * u ^ 2) := by ring
    rw [expand]
    linarith [hsplit, hpert, hk, P1, P2, P3, P4]

end RieszChaos.LimNorm
