module

public import RieszChaos.Proofs.TbGrid2
public import RieszChaos.Proofs.TbEnc
public import RieszChaos.ProofsB.JointMeasurable

/-!
# Lattice entries and their lower bound (brief File 4, continued)

* `tb_J_aesm`: `(z,z') ↦ J_kernel K t z z'` is a.e. strongly measurable for `ν₀`,
  from the joint measurability lemma `aeStronglyMeasurable_pulledBackKernel_joint`
  (this uses the all-order `BaseProfile 2 T f` as an explicit hypothesis).
* `tbEntry D m t a b`: the entry `∬ h_a h_b J_t ∂ν₀`.
* `tb_entry_lower`: for a counted pair at a scale `r`, `tbEntry ≥ (c₀/r) ∫h_a ∫h_b`.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal
open scoped Classical

namespace RieszChaos

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- Joint measurability of the time-integrated pulled-back kernel in the two phase
variables for `ν₀`. -/
lemma tb_J_aesm (hbase : BaseProfile 2 T f) (D : LinearisedPropagatorData 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (ht0 : 0 ≤ t) :
    AEStronglyMeasurable (fun p : Phase × Phase => J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  have hα : IsRieszExponent 2 := by unfold IsRieszExponent; norm_num
  have hjoint : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => pulledBackKernel 2 f D.Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    RieszChaos.ProofsB.aeStronglyMeasurable_pulledBackKernel_joint hbase hα D.frame h0 ht
  have hswap : MeasurePreserving (Prod.map id Prod.swap)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_swap (μ := vlasovMeasure f 0)
      (ν := vlasovMeasure f 0))
  have hjswap := hjoint.comp_measurePreserving hswap
  have hbK : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => bKernel (pulledBackKernel 2 f D.Φ) q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    hjoint.add hjswap
  have hEq : (fun p : Phase × Phase => J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2) =
      fun p : Phase × Phase => ∫ s, bKernel (pulledBackKernel 2 f D.Φ) s p.1 p.2
        ∂(volume.restrict (Set.uIoc 0 t)) := by
    funext p
    unfold J_kernel
    rw [intervalIntegral.integral_of_le ht0, Set.uIoc_of_le ht0]
  rw [hEq]
  have hswap3 : AEStronglyMeasurable
      (fun q : (Phase × Phase) × ℝ => bKernel (pulledBackKernel 2 f D.Φ) q.2 q.1.1 q.1.2)
      (((vlasovMeasure f 0).prod (vlasovMeasure f 0)).prod (volume.restrict (Set.uIoc 0 t))) :=
    hbK.prod_swap
  exact hswap3.integral_prod_right'

/-- Pointwise bound on the time-integrated pieces of the kernel. -/
lemma tb_bKernel_abs_le (Φ : ℝ → ℝ → Phase → Phase) (Cψ CE : ℝ) (hCψ0 : 0 ≤ Cψ)
    (hCE0 : 0 ≤ CE) (s : ℝ) (z z' : Phase) {r : ℝ} (hr : 0 < r)
    (hψ : ‖velocityScore f s (Φ s 0 z)‖ ≤ Cψ ∧ ‖velocityScore f s (Φ s 0 z')‖ ≤ Cψ)
    (hE : ‖rieszField 2 f s (Φ s 0 z).1‖ ≤ CE ∧ ‖rieszField 2 f s (Φ s 0 z').1‖ ≤ CE)
    (hY : r / 4 ≤ ‖(Φ s 0 z).1 - (Φ s 0 z').1‖) :
    |bKernel (pulledBackKernel 2 f Φ) s z z'| ≤ 2 * Cψ * (16 / r ^ 2) + 2 * Cψ * CE := by
  rw [tb_bKernel_eq Φ s z z']
  set Y := (Φ s 0 z).1 - (Φ s 0 z').1 with hYdef
  have hY0 : Y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hY
    linarith
  have hKn : ‖rieszKernel 2 Y‖ ≤ 16 / r ^ 2 := by
    rw [tb_K_norm hY0]
    have hYsq : r ^ 2 / 16 ≤ ‖Y‖ ^ 2 := by
      have : 0 ≤ r / 4 := by linarith
      nlinarith
    have hpos : 0 < r ^ 2 / 16 := by positivity
    calc (‖Y‖ ^ 2)⁻¹ ≤ (r ^ 2 / 16)⁻¹ := inv_anti₀ hpos hYsq
      _ = 16 / r ^ 2 := by field_simp
  have hψd : ‖velocityScore f s (Φ s 0 z) - velocityScore f s (Φ s 0 z')‖ ≤ 2 * Cψ := by
    have := norm_sub_le (velocityScore f s (Φ s 0 z)) (velocityScore f s (Φ s 0 z'))
    linarith [hψ.1, hψ.2]
  have hA := abs_real_inner_le_norm (velocityScore f s (Φ s 0 z) - velocityScore f s (Φ s 0 z'))
    (rieszKernel 2 Y)
  have hB := abs_real_inner_le_norm (velocityScore f s (Φ s 0 z)) (rieszField 2 f s (Φ s 0 z).1)
  have hC := abs_real_inner_le_norm (velocityScore f s (Φ s 0 z')) (rieszField 2 f s (Φ s 0 z').1)
  have e1 : ‖velocityScore f s (Φ s 0 z) - velocityScore f s (Φ s 0 z')‖ * ‖rieszKernel 2 Y‖
      ≤ 2 * Cψ * (16 / r ^ 2) :=
    mul_le_mul hψd hKn (norm_nonneg _) (by positivity)
  have e2 : ‖velocityScore f s (Φ s 0 z)‖ * ‖rieszField 2 f s (Φ s 0 z).1‖ ≤ Cψ * CE :=
    mul_le_mul hψ.1 hE.1 (norm_nonneg _) hCψ0
  have e3 : ‖velocityScore f s (Φ s 0 z')‖ * ‖rieszField 2 f s (Φ s 0 z').1‖ ≤ Cψ * CE :=
    mul_le_mul hψ.2 hE.2 (norm_nonneg _) hCψ0
  have hA' := abs_le.mp (le_trans hA e1)
  have hB' := abs_le.mp (le_trans hB e2)
  have hC' := abs_le.mp (le_trans hC e3)
  rw [abs_le]
  constructor <;> linarith [hA'.1, hA'.2, hB'.1, hB'.2, hC'.1, hC'.2]

/-- The kernel entry of the lattice pair `(a,b)`. -/
noncomputable def tbEntry (D : LinearisedPropagatorData 2 T f) (m : ℕ) (t : ℝ) (a b : Phase) : ℝ :=
  ∫ p, bumpAt m a p.1 * bumpAt m b p.2 * J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2
    ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))

/-- A point of a bump support is within `1/(2m)` of the centre. -/
lemma tb_mem_ball_of_ne {m : ℕ} (hm : 0 < m) {a x : Phase} (hx : bumpAt m a x ≠ 0) :
    x ∈ ball a (1 / (2 * (m : ℝ))) := by
  have : x ∈ Function.support (bumpAt m a) := Function.mem_support.mpr hx
  rwa [support_bumpAt m hm a] at this

/-- Lower bound of a counted lattice entry at one scale (brief File 4, `tb_entry_lower`).
The encounter data enter only through the stability hypothesis `hst`, which is the
conclusion of `tb_encounter_stable`. -/
theorem tb_entry_lower (D : LinearisedPropagatorData 2 T f)
    (h : PathLossProfile T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    {x₀ v v' e : Pos} {δ t₁ c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (ht₁T : t₁ ≤ T)
    (hst : ∀ t ∈ Ioc 0 t₁, ∀ σ ∈ Icc (t / 4) (3 * t / 4), ∀ r ∈ Ioc 0 (c₁ * t),
        ∀ z z' ζ ζ' : Phase, (D.Φ σ 0 z, D.Φ σ 0 z') ∈ tbStates x₀ v v' e (δ / 2) r →
          ‖ζ - z‖ ≤ c₂ * r → ‖ζ' - z'‖ ≤ c₂ * r →
          (D.Φ σ 0 ζ, D.Φ σ 0 ζ') ∈ tbStates x₀ v v' e δ r ∧
          c₀ / r ≤ ∫ s in (0:ℝ)..t, bKernel (pulledBackKernel 2 f D.Φ) s ζ ζ' ∧
          (∀ s ∈ Icc 0 t, (r + |s - σ|) / 4 ≤ ‖(D.Φ s 0 ζ).1 - (D.Φ s 0 ζ').1‖) ∧
          ‖(D.Φ σ 0 ζ).1 - (D.Φ σ 0 ζ').1‖ ≤ 2 * r)
    {t : ℝ} (ht : t ∈ Ioc 0 t₁)
    (hJm : AEStronglyMeasurable (fun p : Phase × Phase => J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
    {σ r : ℝ} (hσ : σ ∈ Icc (t / 4) (3 * t / 4))
    (hr : r ∈ Ioc 0 (c₁ * t))
    {m : ℕ} (hm : 1 ≤ m) (hcm : 2 / (m : ℝ) ≤ c₂ * r)
    {a b : Phase} {p : Phase × Phase}
    (hp : (D.Φ σ 0 p.1, D.Φ σ 0 p.2) ∈ tbStates x₀ v v' e (δ / 2) r)
    (hpa : dist p.1 a ≤ 1 / (m : ℝ)) (hpb : dist p.2 b ≤ 1 / (m : ℝ)) :
    c₀ / r * (∫ z, bumpAt m a z ∂(vlasovMeasure f 0)) * (∫ z, bumpAt m b z ∂(vlasovMeasure f 0))
      ≤ tbEntry D m t a b := by
  obtain ⟨Cψ, hCψ0, hCψ⟩ := tb_score_bound h
  obtain ⟨CE, hCE0, hCE⟩ := tb_field_bound h
  have hm0' : 0 < m := hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have ht0 : 0 < t := ht.1
  have htT : t ≤ T := le_trans ht.2 ht₁T
  have htI : t ∈ profileTimeInterval T := ⟨ht0.le, by linarith⟩
  have hr0 : 0 < r := hr.1
  have hrt : r ≤ c₁ * t := hr.2
  have hrI : r ∈ Ioc 0 (c₁ * t) := hr
  -- stability of the encounter on the bump region
  have hGood : ∀ z z' : Phase, dist z a < 1 / (2 * (m : ℝ)) → dist z' b < 1 / (2 * (m : ℝ)) →
      c₀ / r ≤ J_kernel (pulledBackKernel 2 f D.Φ) t z z' ∧
      ∀ s ∈ Icc 0 t, (r + |s - σ|) / 4 ≤ ‖(D.Φ s 0 z).1 - (D.Φ s 0 z').1‖ := by
    intro z z' hz hz'
    have hA : 1 / (2 * (m : ℝ)) + 1 / (m : ℝ) ≤ 2 / (m : ℝ) := by
      have h1 : 1 / (2 * (m : ℝ)) ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hmR (by linarith)
      have h2 : 2 / (m : ℝ) = 1 / (m : ℝ) + 1 / (m : ℝ) := by ring
      linarith
    have hzp : ‖z - p.1‖ ≤ c₂ * r := by
      rw [← dist_eq_norm]
      have := dist_triangle z a p.1
      rw [dist_comm a p.1] at this
      linarith [dist_comm p.1 a]
    have hzp' : ‖z' - p.2‖ ≤ c₂ * r := by
      rw [← dist_eq_norm]
      have := dist_triangle z' b p.2
      rw [dist_comm b p.2] at this
      linarith [dist_comm p.2 b]
    obtain ⟨-, hJ, hY, -⟩ := hst t ht σ hσ r hrI p.1 p.2 z z' hp hzp hzp'
    exact ⟨hJ, hY⟩
  -- the bump region and the bound on the kernel integral there
  set S : Set (Phase × Phase) := ball a (1 / (2 * (m : ℝ))) ×ˢ ball b (1 / (2 * (m : ℝ))) with hS
  set Bnd : ℝ := 2 * Cψ * (16 / r ^ 2) + 2 * Cψ * CE with hBnd
  have hBnd0 : 0 ≤ Bnd :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hCψ0) (by positivity))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hCψ0) hCE0)
  set M : ℝ := (m : ℝ) ^ 3 * (m : ℝ) ^ 3 * (t * Bnd) with hMdef
  have hJb : ∀ z z' : Phase, dist z a < 1 / (2 * (m : ℝ)) → dist z' b < 1 / (2 * (m : ℝ)) →
      |J_kernel (pulledBackKernel 2 f D.Φ) t z z'| ≤ t * Bnd := by
    intro z z' hz hz'
    obtain ⟨-, hY⟩ := hGood z z' hz hz'
    have hbd : ∀ s ∈ Set.uIoc 0 t, ‖bKernel (pulledBackKernel 2 f D.Φ) s z z'‖ ≤ Bnd := by
      intro s hs
      rw [Set.uIoc_of_le ht0.le] at hs
      have hsI : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
      have hsP : s ∈ profileTimeInterval T := ⟨hsI.1, by linarith [hsI.2]⟩
      have hYs := hY s hsI
      have hYr : r / 4 ≤ ‖(D.Φ s 0 z).1 - (D.Φ s 0 z').1‖ := by
        have : 0 ≤ |s - σ| := abs_nonneg _
        linarith
      rw [Real.norm_eq_abs]
      exact tb_bKernel_abs_le D.Φ Cψ CE hCψ0 hCE0 s z z' hr0
        ⟨hCψ s hsP _, hCψ s hsP _⟩ ⟨hCE s hsP _, hCE s hsP _⟩ hYr
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have h2 : |t - 0| = t := by rw [sub_zero, abs_of_pos ht0]
    rw [h2, Real.norm_eq_abs, mul_comm] at h
    unfold J_kernel
    exact h
  have hAint : Integrable (fun z => bumpAt m a z) (vlasovMeasure f 0) := bumpAt_integrable m a
  have hBint : Integrable (fun z => bumpAt m b z) (vlasovMeasure f 0) := bumpAt_integrable m b
  have hgint : Integrable (fun p : Phase × Phase => c₀ / r * (bumpAt m a p.1 * bumpAt m b p.2))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    (Integrable.mul_prod hAint hBint).const_mul _
  have hcont : ∀ c : Phase, Continuous (bumpAt m c) :=
    fun c => (bumpAt_isSmoothBounded m c).contDiff.continuous
  have hJa := hJm
  have hmeas : AEStronglyMeasurable
      (fun p : Phase × Phase => bumpAt m a p.1 * bumpAt m b p.2 *
        J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    (((hcont a).measurable.comp measurable_fst).mul
      ((hcont b).measurable.comp measurable_snd)).aestronglyMeasurable.mul hJa
  have hSm : MeasurableSet S := measurableSet_ball.prod measurableSet_ball
  have hMint : Integrable (S.indicator (fun _ => M))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    (integrable_const M).indicator hSm
  have hint : Integrable (fun p : Phase × Phase => bumpAt m a p.1 * bumpAt m b p.2 *
      J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    refine Integrable.mono' hMint hmeas (ae_of_all _ fun p => ?_)
    by_cases hpS : p ∈ S
    · rw [Set.indicator_of_mem hpS]
      obtain ⟨hp1, hp2⟩ := hpS
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (bumpAt_nonneg m a p.1),
        abs_of_nonneg (bumpAt_nonneg m b p.2)]
      have hJ := hJb p.1 p.2 hp1 hp2
      exact mul_le_mul (mul_le_mul (bumpAt_le m a p.1) (bumpAt_le m b p.2)
        (bumpAt_nonneg m b p.2) (by positivity)) hJ (abs_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hpS]
      have hz : bumpAt m a p.1 = 0 ∨ bumpAt m b p.2 = 0 := by
        by_contra hc
        push Not at hc
        exact hpS ⟨tb_mem_ball_of_ne hm0' hc.1, tb_mem_ball_of_ne hm0' hc.2⟩
      rcases hz with h0 | h0 <;> simp [h0]
  have hpt : ∀ p : Phase × Phase, c₀ / r * (bumpAt m a p.1 * bumpAt m b p.2) ≤
      bumpAt m a p.1 * bumpAt m b p.2 * J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2 := by
    intro p
    by_cases hz : bumpAt m a p.1 * bumpAt m b p.2 = 0
    · simp [hz]
    · have ha0 : bumpAt m a p.1 ≠ 0 := left_ne_zero_of_mul hz
      have hb0 : bumpAt m b p.2 ≠ 0 := right_ne_zero_of_mul hz
      have hJ := (hGood p.1 p.2 (tb_mem_ball_of_ne hm0' ha0) (tb_mem_ball_of_ne hm0' hb0)).1
      have hnn : 0 ≤ bumpAt m a p.1 * bumpAt m b p.2 :=
        mul_nonneg (bumpAt_nonneg _ _ _) (bumpAt_nonneg _ _ _)
      calc c₀ / r * (bumpAt m a p.1 * bumpAt m b p.2)
          = (bumpAt m a p.1 * bumpAt m b p.2) * (c₀ / r) := by ring
        _ ≤ (bumpAt m a p.1 * bumpAt m b p.2) * J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2 :=
            mul_le_mul_of_nonneg_left hJ hnn
        _ = _ := by ring
  have hmain := integral_mono hgint hint hpt
  have hcm : ∫ p : Phase × Phase, c₀ / r * (bumpAt m a p.1 * bumpAt m b p.2)
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) =
      c₀ / r * ∫ p : Phase × Phase, bumpAt m a p.1 * bumpAt m b p.2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := integral_const_mul _ _
  have hprod : ∫ p : Phase × Phase, bumpAt m a p.1 * bumpAt m b p.2
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) =
      (∫ z, bumpAt m a z ∂(vlasovMeasure f 0)) * (∫ z, bumpAt m b z ∂(vlasovMeasure f 0)) :=
    integral_prod_mul _ _
  rw [hcm, hprod] at hmain
  have hassoc : c₀ / r * (∫ z, bumpAt m a z ∂(vlasovMeasure f 0)) *
      (∫ z, bumpAt m b z ∂(vlasovMeasure f 0)) =
      c₀ / r * ((∫ z, bumpAt m a z ∂(vlasovMeasure f 0)) *
        (∫ z, bumpAt m b z ∂(vlasovMeasure f 0))) := by ring
  unfold tbEntry
  rw [hassoc]
  exact hmain

end RieszChaos
