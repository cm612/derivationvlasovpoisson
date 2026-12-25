module

public import ChaosF.Final.Proofs.SgaDefs
public import ChaosF.Final.Proofs.SgaMA
public import ChaosF.Final.Proofs.SgaRG
public import ChaosF.Final.Proofs.SgaRD
public import ChaosF.Final.Proofs.SgaIA
public import ChaosF.Final.Proofs.SgaIB
public import ChaosF.Final.Proofs.SgaIC
public import ChaosF.Final.Proofs.SgaID
public import ChaosF.Final.Proofs.SgaIE

/-! # Job S-A: the lemmas A0-A7 of `sga_signed_flux` (prefix `sga_`)

* `sga_grad_bd` (A0): `nabla_v phi_t` is continuous and bounded by the bound `K` of the test.
* `sga_A1`: the flux identity at a fixed time, against a bounded measurable `psi`, in the particle form.
* `sga_A2`: the dynamics along the flow (chain rule, on the good set).
* `sga_A4`: the identity `int_0^t int <J,A> = E[R_t] - int_0^t S` (A3 `wea_b` and the flux equation of `flx_F8_proof`).
* `sga_A7`: integrability of `u |-> int <J_u, A_u>` on `[0,t]`.
* `sga_good_meas`: the good set `WeakGood` is measurable (needed to split `E R_t`).
* `sga_R2`: the second moment of the remainder, `E R_t^2 <= C N^4` (from `flx_Main`: force cap, velocity moments).
* `sga_S_bound` (A5): the mean-field term is `<= C K p^2/N` pointwise in `u`, from `hQ` (proved).

The proofs of the sorried lemmas are still open; their statements are the content of this file. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- A0: for a test `φ` of class `WeakTest T pad K` and `t ∈ [0,T]`, `z ↦ nabla_v φ_t(z)` is continuous and `|nabla_v φ_t| <= K`. -/
theorem sga_grad_bd {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hpad : 0 < pad) (hφ : WeakTest T pad K φ) :
    ∀ t ∈ Icc 0 T, Continuous (velocityGrad φ t) ∧ ∀ z : Phase, ‖velocityGrad φ t z‖ ≤ K := by
  intro t ht
  have hwin : t ∈ paddedWindow T pad := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsm : ContDiff ℝ 4 (φ t) := hφ.smooth_phase t hwin
  have hgrad : ∀ z : Phase, velocityGrad φ t z =
      (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (φ t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    intro z
    unfold velocityGrad gradient
    congr 1
    have hd : HasFDerivAt (fun v : Pos => φ t (z.1, v))
        ((fderiv ℝ (φ t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
      ((ContDiff.differentiable hsm (by norm_num) (z.1, z.2)).hasFDerivAt).comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
    exact hd.fderiv
  constructor
  · have hcont1 : Continuous (fun z : Phase => fderiv ℝ (φ t) (z.1, z.2)) :=
      (ContDiff.continuous_fderiv hsm (by norm_num)).comp (continuous_fst.prodMk continuous_snd)
    have hcont2 : Continuous (fun z : Phase =>
        (fderiv ℝ (φ t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
      hcont1.clm_comp continuous_const
    have hcont3 := (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp hcont2
    have hfun : velocityGrad φ t = fun z : Phase =>
        (InnerProductSpace.toDual ℝ Pos).symm
          ((fderiv ℝ (φ t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := funext hgrad
    rw [hfun]
    exact hcont3
  · intro z
    rw [hgrad z, LinearIsometryEquiv.norm_map]
    have h1 := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ (φ t) (z.1, z.2))
      (ContinuousLinearMap.inr ℝ Pos Pos)
    have h2 : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 := le_of_eq (ContinuousLinearMap.norm_inr ℝ Pos Pos)
    have h3 : ‖fderiv ℝ (φ t) (z.1, z.2)‖ ≤ K := by
      rw [← norm_iteratedFDeriv_one]
      exact hφ.bounded t hwin (z.1, z.2) 1 (by norm_num)
    calc ‖(fderiv ℝ (φ t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖
        ≤ ‖fderiv ℝ (φ t) (z.1, z.2)‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ := h1
      _ ≤ K * 1 := mul_le_mul h3 h2 (norm_nonneg _) (hφ.K_pos.le)
      _ = K := mul_one K

/-- A4 (identity): `int_0^t int <J_u, A_u> du = E[R_t] - int_0^t S(u) du`, with `R_t = sgaRem` and `S = sgaS`.
Ingredients: the flux equation `flx_F8_proof` (for this `J`, through `flx_Rep`), the Vlasov identity `wea_b`, the dynamics `sga_A2`,
the marginal identity `E nu_u(h) = int h dg_u - int h f_u`, and `int (K * J_phi)(dg - f) = - int <A, E_N - E> f` (K odd). -/
theorem sga_A4 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K : ℝ) (hT : 0 < T)
    (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hM : sgaFlxMain ζ β T pad C₀ c₀)
    (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (φ : ℝ → Phase → ℝ) (hφ : WeakTest T pad K φ)
    (N : ℕ) (hN : 2 ≤ N) (J : ℝ → Phase → Pos) (hJ : sgaIsFlux ζ β T f N hN J) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∫ u in Icc 0 t, ∫ z, inner ℝ (J u z) (velocityGrad φ u z) =
      (∫ Z₀, sgaRem ζ β f φ t Z₀ ∂(productLaw f 0 N)) - ∫ u in (0 : ℝ)..t, sgaS ζ β f φ N hN u := by
  have hN1 : 1 ≤ N := by omega
  have hK : 0 < K := hφ.K_pos
  have hT0 : (0 : ℝ) ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have hPr : IsProbabilityMeasure (productLaw f 0 N) := ChaosF.Proofs.tag_productLaw_prob hf N
  obtain ⟨CB, hCB, hB⟩ := ChaosF.Proofs.flx_F7_proof ζ hζ β hβ T pad C₀ c₀ hM (ChaosF.Proofs.flx_F5_proof ζ β T pad C₀ c₀ hζ)
    (ChaosF.Proofs.flx_F6_proof ζ hζ β hβ T pad C₀ c₀ hM (ChaosF.Proofs.flx_F5_proof ζ β T pad C₀ c₀ hζ))
  obtain ⟨M, hM'⟩ := ChaosF.Proofs.sgi_X_bound ζ hζ β hβ T pad C₀ c₀ K hT hpad f φ hf hφ hN
  have hXm := ChaosF.Proofs.sgi_X_meas ζ hζ β T pad C₀ c₀ K hT hpad f φ hf hφ hN
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ → ℝ, ∀ u, H u =
      ∫ Z : Config N, ChaosF.Proofs.sgiX ζ β f φ (win_cl T u) Z ∂(productLaw f 0 N) := ⟨_, fun u => rfl⟩
  have hHm : Measurable H := by
    have h := hXm.stronglyMeasurable.integral_prod_right' (ν := productLaw f 0 N)
    have e : H = fun x => ∫ Z : Config N, ChaosF.Proofs.sgiX ζ β f φ (win_cl T x) Z ∂(productLaw f 0 N) :=
      funext hHdef
    rw [e]
    exact h.measurable
  have hHb : ∀ u, ‖H u‖ ≤ M := by
    intro u
    rw [hHdef u]
    have h1 : ∀ Z : Config N, ‖ChaosF.Proofs.sgiX ζ β f φ (win_cl T u) Z‖ ≤ M := fun Z => by
      rw [Real.norm_eq_abs]; exact hM' _ (win_cl_mem hT u) Z
    have := norm_integral_le_of_norm_le_const (μ := productLaw f 0 N)
      (f := fun Z : Config N => ChaosF.Proofs.sgiX ζ β f φ (win_cl T u) Z) (C := M) (ae_of_all _ h1)
    simpa using this
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  -- Fubini over the time interval and the particle law
  have hint : Integrable (fun q : Config N × ℝ => ChaosF.Proofs.sgiX ζ β f φ (win_cl T q.2) q.1)
      ((productLaw f 0 N).prod (volume.restrict (Ioc (0 : ℝ) t))) := by
    refine (integrable_const M).mono' ?_ (ae_of_all _ fun q => ?_)
    · exact (hXm.comp (measurable_snd.prodMk measurable_fst)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hM' _ (win_cl_mem hT _) _
  have hFub := integral_integral_swap (μ := productLaw f 0 N) (ν := volume.restrict (Ioc (0 : ℝ) t))
    (f := fun (Z : Config N) (u : ℝ) => ChaosF.Proofs.sgiX ζ β f φ (win_cl T u) Z) hint
  -- the remainder as a time integral, almost surely
  have hgood : ∀ᵐ Z ∂(productLaw f 0 N), Z ∈ goodInitial ζ β :=
    ChaosF.Proofs.fe_good_ae ζ hζ β hf hN1
  have hpath : ∀ᵐ Z ∂(productLaw f 0 N), sgaRem ζ β f φ t Z =
      ∫ u in Ioc (0 : ℝ) t, ChaosF.Proofs.sgiX ζ β f φ (win_cl T u) Z := by
    filter_upwards [hgood] with Z hZ
    rw [ChaosF.Proofs.sgi_path ζ hζ β hβ T pad C₀ c₀ K hT hpad f φ hf hφ hN Z hZ t ht,
      intervalIntegral.integral_of_le hT0]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)

    rw [win_cl_eq ⟨hu.1.le, hu.2.trans htT⟩]
  have hLHS1 : ∫ Z, sgaRem ζ β f φ t Z ∂(productLaw f 0 N) = ∫ u in Ioc (0 : ℝ) t, H u := by
    rw [integral_congr_ae hpath]
    simp only [hHdef]
    exact hFub
  -- the time-fixed identity
  have hid : ∀ u ∈ Ioc (0 : ℝ) t, H u = (∫ z, inner ℝ (velocityGrad φ u z) (J u z)) + sgaS ζ β f φ N hN u := by
    intro u hu
    have hu' : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.trans htT⟩
    have hIE := ChaosF.Proofs.sgi_IE ζ hζ β hf hN u hu'
      (lt_of_le_of_lt (hB f hf N hN u hu') ENNReal.ofReal_lt_top)
    have h1 := ChaosF.Proofs.sgi_fixed ζ hζ β hβ T pad C₀ c₀ K hT hpad f φ hf hφ hN J hJ u hu' hIE
    have h2 := ChaosF.Proofs.sgi_KJ_split ζ hζ β hβ T pad C₀ c₀ K hT hpad f φ hf hφ hN J hJ u hu' hIE
    rw [hHdef u, win_cl_eq hu', h1]
    unfold sgaS
    linarith [h2]
  -- integrability
  have hA7 := sga_A7 ζ hζ β hβ T pad C₀ c₀ K hT hpad hM f hf φ hφ N hN J hJ t ht
  have hJint : IntegrableOn (fun u => ∫ z, inner ℝ (velocityGrad φ u z) (J u z)) (Ioc 0 t) := by
    have e : (fun u => ∫ z, inner ℝ (velocityGrad φ u z) (J u z)) =
        (fun u => ∫ z, inner ℝ (J u z) (velocityGrad φ u z)) := by
      funext u
      exact integral_congr_ae (ae_of_all _ fun z => real_inner_comm _ _)
    rw [e]
    exact hA7.mono_set Ioc_subset_Icc_self
  have hHint : IntegrableOn H (Ioc (0 : ℝ) t) :=
    (integrable_const M).mono' hHm.aestronglyMeasurable (ae_of_all _ fun u => hHb u)
  have hSint : IntegrableOn (fun u => sgaS ζ β f φ N hN u) (Ioc (0 : ℝ) t) := by
    refine (hHint.sub hJint).congr_fun (fun u hu => ?_) measurableSet_Ioc
    have := hid u hu
    rw [Pi.sub_apply]
    linarith
  have hsplit : ∫ u in Ioc (0 : ℝ) t, (∫ z, inner ℝ (velocityGrad φ u z) (J u z)) =
      (∫ u in Ioc (0 : ℝ) t, H u) - ∫ u in Ioc (0 : ℝ) t, sgaS ζ β f φ N hN u := by
    rw [← integral_sub hHint hSint]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    have := hid u hu

    linarith
  have hL : ∫ u in Icc (0 : ℝ) t, ∫ z, inner ℝ (J u z) (velocityGrad φ u z) =
      ∫ u in Ioc (0 : ℝ) t, ∫ z, inner ℝ (velocityGrad φ u z) (J u z) := by
    rw [integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
    exact integral_congr_ae (ae_of_all _ fun z => real_inner_comm _ _)
  rw [hL, hsplit, hLHS1, intervalIntegral.integral_of_le hT0]

/-- A5 (the mean-field term, from the input `hQ`): `|S(u)| <= CS K p^2/N` for `u in [0,T]`. -/
theorem sga_S_bound (ζ : ℝ → ℝ) (β : ℝ) (T pad C₀ c₀ : ℝ) (hpad : 0 < pad) (hQ : sgaQuad ζ β T pad C₀ c₀)
    (hM : sgaFlxMain ζ β T pad C₀ c₀) :
    ∃ CS : ℝ, 0 < CS ∧ ∀ (f : ℝ → Phase → ℝ), ChaosData T pad C₀ c₀ f → ∀ (φ : ℝ → Phase → ℝ) (K : ℝ),
      WeakTest T pad K φ → ∀ (N : ℕ) (hN : 2 ≤ N), ∀ u ∈ Icc 0 T,
        |sgaS ζ β f φ N hN u| ≤ CS * K * likelihoodScale N ^ 2 / N := by
  obtain ⟨C, hC, hb⟩ := hQ hM
  refine ⟨C, hC, fun f hf φ K hφ N hN u hu => ?_⟩
  have hK : 0 ≤ K := hφ.K_pos.le
  obtain ⟨hcont, hbd⟩ := sga_grad_bd hpad hφ u hu
  exact hb f hf N hN u hu (velocityGrad φ u) K hcont.measurable hK hbd

end ChaosF
