module

public import RieszChaos.ProofsB.Dense.PositiveProductRate
public import RieszChaos.ProofsB.Dense.ScaledSummability

/-! # From true marginal Fisher blocks to the local perturbation input -/

@[expose] public section
namespace RieszChaos
open Filter Set MeasureTheory
open scoped ENNReal Topology

structure DenseLocalPositiveBlocks (A T : ℝ) (k : ℕ→ℕ) (r : ℕ→ℝ) (D : Set ℝ)
    (X : CbSmoothProfile→FixedDatumRaw) (u : CbSmoothProfile) (V₀ : Set CbSmoothProfile)
    (c C : ℝ) where
  V : Set CbSmoothProfile
  hVopen : IsOpen V
  hVzero : (0:CbSmoothProfile)∈V
  hVsub : V⊆V₀
  huV : ∀ v∈V, u+v∈profileOA (A+1)
  ell : ℕ→ℕ
  a : ℕ→ℝ
  ha : ∀ l, 0<a l
  perturb : ((l : ℕ) → ParameterSpace (ell l)) → CbSmoothProfile
  hPerturb : Measurable perturb
  support_ae : ∀ᵐ p ∂(Measure.infinitePi fun l=>uniformParameterMeasure (a l) (ell l)),
    perturb p∈V
  s : ℕ→ℕ
  m : ℕ→ℕ
  hs : StrictMono s
  hk : ∀ j, k (s j) ≤ s j
  hr : ∀ j, 1 ≤ r (s j)
  hWindow : ∀ j : ℕ, ((j:ℝ)+1)^2*r (s j) ≤ Real.log (m j:ℝ)
  cI : ℝ
  Cstar : ℝ
  hcI : 0<cI
  hCs : 0<Cstar
  hJoint : ∀ (j : ℕ) choice, Measurable (fun p : CbSmoothProfile × ℝ =>
    ENNReal.ofReal (Real.exp ((j:ℝ)*r (s j)) *
      denseProfileAffinity k X (u+p.1) (s j) choice p.2))
  hMeas : ∀ j choice t, Measurable (fun p =>
    denseProfileAffinity k X (u+perturb p) (s j) choice t)
  mesh : ∀ᶠ j in atTop, 2 ≤ m j ∧ (m j:ℝ) ≤ (s j:ℝ)^((1:ℝ)/10000) ∧
    (ell j:ℝ) ≤ C*(m j:ℝ)^6 ∧ (s j:ℝ)^(-(1:ℝ)/100) ≤ a j ∧
      (1/2:ℝ) ≤ posteriorP (s j) (k (s j))
  cert : ∀ t∈D∪Ioc (0:ℝ) T, ∀ᶠ j in atTop, ∀ choice : FixedQChoice,
    Nonempty (DensePositiveBlockCertificate j (m j) 6 (s j) (k (s j))
      (a j) T t c C Cstar (cI*t*Real.log (m j:ℝ)) choice (fun p=>X (u+perturb p))
      (Measure.infinitePi fun l : {l : ℕ // l ≠ j} => uniformParameterMeasure (a l.1) (ell l.1)))

/-- A local perturbation construction with positive-part information on
each active block supplies fixed-time summability of actual observed
affinities. The subsequence and perturbation law do not depend on time
or the reference choice. -/
theorem dense_local_affinity_from_positive_blocks {A T : ℝ} {k : ℕ→ℕ} {r : ℕ→ℝ}
    {D : Set ℝ} {X : CbSmoothProfile→FixedDatumRaw} (hD : D⊆Ioc (0:ℝ) T)
    (hx : ∀ u∈profileOA (A+1), IsSmoothFixedDatum T (X u))
    (c C : ℝ) (hc : 0<c) (hC : 0<C)
    (h : ∀ u∈profileOA A, ∀ V₀ : Set CbSmoothProfile,
      IsOpen V₀ → (0:CbSmoothProfile)∈V₀ → Nonempty (DenseLocalPositiveBlocks A T k r D X u V₀ c C)) :
    DenseLocalAffinityInput A T k r D X := by
  intro u hu V₀ hV₀ h0
  obtain ⟨B⟩ := h u hu V₀ hV₀ h0
  letI (l : ℕ) : IsProbabilityMeasure (uniformParameterMeasure (B.a l) (B.ell l)) :=
    isProbabilityMeasure_uniformParameterMeasure (B.ha l)
  let μ := Measure.infinitePi fun l=>uniformParameterMeasure (B.a l) (B.ell l)
  let ν := μ.map B.perturb
  have hP : MeasurePreserving B.perturb μ ν := ⟨B.hPerturb,rfl⟩
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (μ := μ) B.hPerturb.aemeasurable).2 inferInstance
  have hνS : ∀ᵐ v ∂ν,v∈B.V :=
    (ae_map_iff B.hPerturb.aemeasurable B.hVopen.measurableSet).2 B.support_ae
  refine ⟨B.V,ν,B.s,B.hVopen,B.hVzero,B.hVsub,B.huV,hν,hνS,B.hs,B.hJoint,?_⟩
  intro t ht choice
  have hTime : t∈Ioc (0:ℝ) T := ht.elim (fun H=>hD H) id
  have hFix : t∈fixedTimeInterval T := ⟨hTime.1.le,hTime.2⟩
  obtain ⟨b,hb,H⟩ := dense_positive_rate_under_product c C hc hC
  obtain ⟨ρ,hρ,hlim,hPos⟩ := H B.Cstar B.hCs
  let g (j : ℕ) (p : (l : ℕ) → ParameterSpace (B.ell l)) :=
    denseProfileAffinity k X (u+B.perturb p) (B.s j) choice t
  have hMean : ∀ᶠ j in atTop, (∫⁻ p, ENNReal.ofReal (g j p) ∂μ)  ≤ 
      ENNReal.ofReal (2*Real.exp (-((b*B.cI)*t*Real.log (B.m j:ℝ)))) := by
    have hsmall := (hlim.comp B.hs.tendsto_atTop).eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
    filter_upwards [B.cert t ht,B.mesh,hsmall] with j hj hmesh he
    obtain ⟨cert⟩ := hj choice
    obtain ⟨hm,hmN,hd,hw,hp⟩ := hmesh
    refine (hPos B.ell B.a B.ha j (B.m j) 6 (B.s j) (k (B.s j)) (B.hk j) hFix choice
      (fun p=>X (u+B.perturb p)) hm hmN hd hw hTime.1 hp (B.hMeas j choice t) cert).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [show -(b*(B.cI*t*Real.log (B.m j:ℝ))) = -((b*B.cI)*t*Real.log (B.m j:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right (by have hh : ρ (B.s j)<1 := he; linarith) (Real.exp_nonneg _)
  have hBdd (j : ℕ) : ∀ᵐ p ∂μ,g j p ≤ 1 := by
    filter_upwards [B.support_ae] with p hp
    exact dense_marginal_affinity_le_one _ ((hx _ (B.huV _ hp)).toFinite 6) hFix (B.hk j) choice
  have hSum := dense_scaled_mean_summable μ g (fun j=>r (B.s j)) (fun j=>Real.log (B.m j:ℝ))
    (b*B.cI) 2 t (mul_pos hb B.hcI) (by norm_num) hTime.1 hBdd B.hr B.hWindow hMean
  have hMap (j : ℕ) : (∫⁻ v, ENNReal.ofReal (Real.exp ((j:ℝ)*r (B.s j)) *
      denseProfileAffinity k X (u+v) (B.s j) choice t) ∂ν) =
      ∫⁻ p, ENNReal.ofReal (Real.exp ((j:ℝ)*r (B.s j))*g j p) ∂μ := by
    exact (hP.lintegral_comp ((B.hJoint j choice).comp (measurable_id.prodMk (measurable_const (a := t))))).symm
  simpa only [hMap] using hSum

end RieszChaos
