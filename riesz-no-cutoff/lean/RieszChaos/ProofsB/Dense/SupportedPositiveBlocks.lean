module

public import RieszChaos.ProofsB.Dense.LocalFromPositiveBlocks
public import RieszChaos.ProofsB.Dense.JointProfileAffinity
public import RieszChaos.ProofsB.Dense.SupportedAffinityFubini

/-! # The actual local block law needs no external measurability premises -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory
open scoped ENNReal Topology

/-- Finite-dimensional posterior certificates in a single supported
continuous perturbation series. All measurability of the affinities is
derived from the actual profile and Newton flow. -/
structure DenseSupportedPositiveBlocks (A T : ℝ) (k : ℕ→ℕ) (r : ℕ→ℝ) (D : Set ℝ)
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
  hPerturb : Continuous perturb
  support : ∀ p, perturb p∈V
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
  mesh : ∀ᶠ j in atTop, 2 ≤ m j ∧ (m j:ℝ) ≤ (s j:ℝ)^((1:ℝ)/10000) ∧
    (ell j:ℝ) ≤ C*(m j:ℝ)^6 ∧ (s j:ℝ)^(-(1:ℝ)/100) ≤ a j ∧
      (1/2:ℝ) ≤ posteriorP (s j) (k (s j))
  cert : ∀ t∈D∪Ioc (0:ℝ) T, ∀ᶠ j in atTop, ∀ choice : FixedQChoice,
    Nonempty (DensePositiveBlockCertificate j (m j) 6 (s j) (k (s j))
      (a j) T t c C Cstar (cI*t*Real.log (m j:ℝ)) choice
      (fun p=>denseCanonicalDatum (X (u+perturb p)))
      (Measure.infinitePi fun l : {l : ℕ // l ≠ j} => uniformParameterMeasure (a l.1) (ell l.1)))

set_option maxHeartbeats 700000 in
/-- Scalar summability of the observed affinities on the true product
law, including the actual small observation fraction correction. -/
theorem dense_supported_positive_summable {A T : ℝ} {k : ℕ→ℕ} {r : ℕ→ℝ} {D : Set ℝ}
    {X : CbSmoothProfile→FixedDatumRaw} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {c C : ℝ} (hc : 0<c) (hC : 0<C) (hA : 0≤A) (hT : 0≤T)
    (hD : D⊆Ioc (0:ℝ) T) (hx : ∀ u∈profileOA (A+1),IsSmoothFixedDatum T (X u))
    (hi : ∀ u∈profileOA (A+1),fixedDatumInitial (X u)=normalizedExpDensity u)
    (U : DenseCommonFrameBounds (A+1) T X)
    (B : DenseSupportedPositiveBlocks A T k r D X u V₀ c C)
    {t : ℝ} (ht : t∈D∪Ioc (0:ℝ) T) (choice : FixedQChoice) :
    let μ := Measure.infinitePi fun l=>uniformParameterMeasure (B.a l) (B.ell l)
    (∑' j : ℕ,∫⁻ p, ENNReal.ofReal (Real.exp ((j:ℝ)*r (B.s j))*
      denseProfileAffinity k (denseCanonicalDatum ∘ X) (u+B.perturb p) (B.s j) choice t) ∂μ)≠⊤ := by
  let μ := Measure.infinitePi fun l=>uniformParameterMeasure (B.a l) (B.ell l)
  letI (l : ℕ) : IsProbabilityMeasure (uniformParameterMeasure (B.a l) (B.ell l)) :=
    isProbabilityMeasure_uniformParameterMeasure (B.ha l)
  let Y := denseCanonicalDatum ∘ X
  have ht' := ht.elim (fun H=>hD H) id
  have hFix : t∈fixedTimeInterval T := ⟨ht'.1.le,ht'.2⟩
  let g (j : ℕ) (p : (l : ℕ) → ParameterSpace (B.ell l)) :=
    denseProfileAffinity k Y (u+B.perturb p) (B.s j) choice t
  have hMeas (j : ℕ) : Measurable (g j) := by
    let L (p : (l : ℕ) → ParameterSpace (B.ell l)) : profileOA (A+1) :=
      ⟨u+B.perturb p,B.huV _ (B.support p)⟩
    have hL : Measurable L := ((continuous_const.add B.hPerturb).subtype_mk _).measurable
    let t' : fixedTimeInterval T := ⟨t,hFix⟩
    have H := dense_joint_profile_affinity (show 0≤A+1 by linarith) hT hx hi U
      (B.s j) (k (B.s j)) choice
    change Measurable ((fun q : profileOA (A+1)×fixedTimeInterval T =>
        denseActualMarginalAffinity choice (B.s j) (k (B.s j)) (denseCanonicalNewton (B.s j))
          (fixedDatumProfile (X q.1)) q.2) ∘
      (fun p : (l : ℕ) → ParameterSpace (B.ell l)=>(L p,t')))
    exact H.comp (hL.prodMk (measurable_const (a:=t')) )
  obtain ⟨b,hb,H⟩ := dense_positive_rate_under_product c C hc hC
  obtain ⟨ρ,hρ,hlim,hPos⟩ := H B.Cstar B.hCs
  have hMean : ∀ᶠ j in atTop, (∫⁻ p,ENNReal.ofReal (g j p) ∂μ) ≤
      ENNReal.ofReal (2*Real.exp (-((b*B.cI)*t*Real.log (B.m j:ℝ)))) := by
    have hsmall := (hlim.comp B.hs.tendsto_atTop).eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
    filter_upwards [B.cert t ht,B.mesh,hsmall] with j hj hmesh he
    obtain ⟨cert⟩ := hj choice
    obtain ⟨hm,hmN,hd,hw,hp⟩ := hmesh
    refine (hPos B.ell B.a B.ha j (B.m j) 6 (B.s j) (k (B.s j)) (B.hk j) hFix choice
      (fun p=>Y (u+B.perturb p)) hm hmN hd hw ht'.1 hp (hMeas j) cert).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [show -(b*(B.cI*t*Real.log (B.m j:ℝ))) = -((b*B.cI)*t*Real.log (B.m j:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right (by have hh : ρ (B.s j)<1 := he; linarith) (Real.exp_nonneg _)
  have hBdd (j : ℕ) : ∀ᵐ p ∂μ,g j p≤1 := Filter.Eventually.of_forall fun p=>
    dense_marginal_affinity_le_one _
      ((dense_canonical_datum_smooth (hx _ (B.huV _ (B.support p)))).toFinite 6) hFix (B.hk j) choice
  exact dense_scaled_mean_summable μ g (fun j=>r (B.s j)) (fun j=>Real.log (B.m j:ℝ))
    (b*B.cI) 2 t (mul_pos hb B.hcI) (by norm_num) ht'.1 hBdd B.hr B.hWindow hMean

end RieszChaos.ProofsB
