module

public import ChaosF.Final.Proofs.FinDens
public import RepulsiveChaos.Final.Proofs.Elementary
public import CoulombCutoff.Infra.Probability.Entropy
public import CoulombCutoff.Infra.Probability.Superadditivity
public import CoulombCutoff.Infra.Probability.Pinsker

/-! # Part F, main_result: entropy identity (F4) and total variation bound (F5) for a general force `K`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter Topology Classical
open scoped ENNReal

theorem fin_ref_withDensity {f : ℝ → Phase → ℝ} {t : ℝ} (ht : fin_Dens f t) (N : ℕ) :
    productLaw f t N = (volume : Measure (Config N)).withDensity
      (fun Z => ∏ i, ENNReal.ofReal (f t (Z i))) :=
  CoulombCutoff.initialLaw_eq_withDensity ht.meas

theorem fin_prod_prob {f : ℝ → Phase → ℝ} {t : ℝ} (ht : fin_Dens f t) (k : ℕ) :
    IsProbabilityMeasure (productLaw f t k) := by
  haveI : IsProbabilityMeasure (volume.withDensity (fun z => ENNReal.ofReal (f t z))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ht.int (ae_of_all _ fun z => (ht.pos z).le), ht.one,
      ENNReal.ofReal_one]
  change IsProbabilityMeasure (Measure.pi fun _ : Fin k => volume.withDensity (fun z => ENNReal.ofReal (f t z)))
  infer_instance

/-- The density ratio `g = F_N(t)/f_t^{⊗N}` on the good set (`1` off it). -/
theorem fin_ratio {K : Pos → Pos} (hK : General.FlowKernel K) {f : ℝ → Phase → ℝ} {N : ℕ}
    {t : ℝ} (h0 : fin_Dens f 0) (ht : fin_Dens f t) (hN : 1 ≤ N) :
    ∃ g : Config N → ℝ, Measurable g ∧ (∀ Z, 0 < g Z) ∧
      General.particleLaw (N := N) K f t = (productLaw f t N).withDensity (fun Z => ENNReal.ofReal (g Z)) ∧
      ∀ Z ∈ General.goodInitial K, Real.log (g (General.flow K t Z)) = General.likelihood K f t Z := by
  obtain ⟨hm, hnull, _, _, _, _⟩ := BarrierProofs.bf_flow_general K hK N hN
  have hden := fin_density hK h0 hN
  have hR := fin_ref_withDensity ht N
  have hFm : Measurable (fun Z : Config N => General.particleDensity K f t Z) :=
    hden.1.comp (measurable_const.prodMk measurable_id)
  have hrm : Measurable (fun Z : Config N => ∏ i, f t (Z i)) :=
    Finset.measurable_prod _ (fun i _ => ht.meas.comp (measurable_pi_apply i))
  have hrpos : ∀ Z : Config N, 0 < ∏ i, f t (Z i) := fun Z => Finset.prod_pos (fun i _ => ht.pos _)
  have hFpos : ∀ Z : Config N, Z ∈ General.goodInitial K → 0 < General.particleDensity K f t Z := by
    intro Z hZ
    unfold General.particleDensity
    rw [if_pos hZ]
    exact Finset.prod_pos (fun i _ => h0.pos _)
  let g : Config N → ℝ := fun Z =>
    if Z ∈ General.goodInitial K then General.particleDensity K f t Z / ∏ i, f t (Z i) else 1
  have hgm : Measurable g := Measurable.ite hm (hFm.div hrm) measurable_const
  have hgpos : ∀ Z, 0 < g Z := by
    intro Z
    simp only [g]
    split_ifs with hZ
    · exact div_pos (hFpos Z hZ) (hrpos Z)
    · norm_num
  refine ⟨g, hgm, hgpos, ?_, ?_⟩
  · have hρm : Measurable (fun Z : Config N => ∏ i, ENNReal.ofReal (f t (Z i))) :=
      Finset.measurable_prod _ (fun i _ => (ENNReal.measurable_ofReal.comp ht.meas).comp (measurable_pi_apply i))
    have hgm' : Measurable (fun Z => ENNReal.ofReal (g Z)) := ENNReal.measurable_ofReal.comp hgm
    rw [(hden.2.2.1 t), hR, ← withDensity_mul _ hρm hgm']
    apply withDensity_congr_ae
    have hgae : ∀ᵐ Z : Config N ∂volume, Z ∈ General.goodInitial K := ae_iff.mpr hnull
    filter_upwards [hgae] with Z hZ
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (ht.pos _).le),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => (ht.pos _).le))]
    change ENNReal.ofReal (General.particleDensity K f t Z) = ENNReal.ofReal ((∏ i, f t (Z i)) * g Z)
    unfold g
    rw [if_pos hZ, mul_div_cancel₀ _ (hrpos Z).ne']
  · intro Z hZ
    have hZF := BarrierProofs.bf_flow_good hZ t
    unfold General.likelihood
    rw [if_pos hZ]
    simp only [g, if_pos hZF]
    rw [Real.log_div (hFpos _ hZF).ne' (hrpos _).ne']
    rfl

/-- **F4**: the relative entropy of `F_N(t)` with respect to `f_t^{⊗N}` is the integral of the likelihood. -/
theorem fin_kl {K : Pos → Pos} (hK : General.FlowKernel K) {f : ℝ → Phase → ℝ} {N : ℕ}
    {t : ℝ} (h0 : fin_Dens f 0) (ht : fin_Dens f t) (hN : 1 ≤ N)
    (hi : Integrable (General.likelihood K f t) (productLaw f 0 N)) :
    klDiv (General.particleLaw (N := N) K f t) (productLaw f t N) =
      ENNReal.ofReal (∫ Z, General.likelihood K f t Z ∂(productLaw f 0 N)) := by
  obtain ⟨hmeas, hnull, _, hjoint, _, _⟩ := BarrierProofs.bf_flow_general K hK N hN
  have hden := fin_density hK h0 hN
  haveI : IsProbabilityMeasure (productLaw f t N) := fin_prod_prob ht N
  haveI : IsProbabilityMeasure (productLaw f 0 N) := fin_prod_prob h0 N
  haveI : IsProbabilityMeasure (General.particleLaw (N := N) K f t) := hden.2.1 t
  obtain ⟨g, hgm, hgpos, hLaw, hgl⟩ := fin_ratio hK h0 ht hN (t := t)
  have hfm : Measurable (General.flow (N := N) K t) :=
    hjoint.comp (measurable_const.prodMk measurable_id)
  have hR0 : productLaw f 0 N ≪ volume := by
    rw [fin_ref_withDensity h0 N]
    exact withDensity_absolutelyContinuous _ _
  have hgae : ∀ᵐ Z : Config N ∂(productLaw f 0 N), Z ∈ General.goodInitial K :=
    hR0.ae_le (ae_iff.mpr hnull)
  have heq : (fun Z => Real.log (g (General.flow K t Z))) =ᵐ[productLaw f 0 N]
      General.likelihood K f t :=
    hgae.mono (fun Z hZ => hgl Z hZ)
  have hlogm : Measurable (fun Z => Real.log (g Z)) := Real.measurable_log.comp hgm
  have hint' : Integrable (fun Z => Real.log (g Z)) (General.particleLaw (N := N) K f t) := by
    unfold General.particleLaw
    exact (integrable_map_measure hlogm.aestronglyMeasurable hfm.aemeasurable).mpr (hi.congr heq.symm)
  have hiteq : ∫ Z, Real.log (g Z) ∂(General.particleLaw (N := N) K f t) =
      ∫ Z, General.likelihood K f t Z ∂(productLaw f 0 N) := by
    unfold General.particleLaw
    rw [integral_map hfm.aemeasurable hlogm.aestronglyMeasurable]
    exact integral_congr_ae heq
  have hmass : ∫⁻ Z, ENNReal.ofReal (g Z) ∂(productLaw f t N) = 1 := by
    have he : (∫⁻ Z, ENNReal.ofReal (g Z) ∂(productLaw f t N)) =
        ((productLaw f t N).withDensity (fun Z => ENNReal.ofReal (g Z))) univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [he, ← hLaw]
    exact measure_univ
  rw [hLaw] at hint'
  rw [hLaw, CoulombCutoff.klDiv_withDensity_eq_integral_log (productLaw f t N) g hgm hgpos hmass hint', ← hLaw,
    hiteq]

theorem fin_base_prob {f : ℝ → Phase → ℝ} {t : ℝ} (ht : fin_Dens f t) :
    IsProbabilityMeasure (volume.withDensity (fun z => ENNReal.ofReal (f t z))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ht.int (ae_of_all _ fun z => (ht.pos z).le), ht.one,
    ENNReal.ofReal_one]

/-- **F5**: the total variation of the `m`-marginal, from the entropy bound `B`. -/
theorem fin_marg {K : Pos → Pos} (hK : General.FlowKernel K) {f : ℝ → Phase → ℝ} {N : ℕ}
    {t : ℝ} (h0 : fin_Dens f 0) (ht : fin_Dens f t) (hN : 1 ≤ N)
    (hi : Integrable (General.likelihood K f t) (productLaw f 0 N)) {B : ℝ} (hB : 0 ≤ B)
    (hC : ∫ Z, General.likelihood K f t Z ∂(productLaw f 0 N) ≤ B) :
    ∀ (m : ℕ) (hm₁ : 1 ≤ m) (hm : m ≤ N),
      tvDist (marginal (General.particleLaw (N := N) K f t) m hm) (productLaw f t m) / 2 ≤
        Real.sqrt 2 * Real.sqrt ((m : ℝ) * B / N) := by
  intro m hm₁ hm
  have hent := fin_kl hK h0 ht hN hi
  have hden := fin_density hK h0 hN
  haveI : IsProbabilityMeasure (General.particleLaw (N := N) K f t) := hden.2.1 t
  haveI : IsProbabilityMeasure (productLaw f t m) := fin_prod_prob ht m
  haveI : IsProbabilityMeasure (productLaw f t N) := fin_prod_prob ht N
  have hP : ∀ σ : Equiv.Perm (Fin N),
      (General.particleLaw (N := N) K f t).map (fun Z i => Z (σ i)) = General.particleLaw (N := N) K f t :=
    fun σ => fin_exch hK hN t σ
  haveI := fin_base_prob ht
  have hs := CoulombCutoff.klDiv_marginal_mul_le (volume.withDensity (fun z => ENNReal.ofReal (f t z)))
    (n := N / m) (k := m) (Nat.div_mul_le_self N m) (General.particleLaw (N := N) K f t) hP hm
  have hsup : ((N / m : ℕ) : ℝ≥0∞) * klDiv (marginal (General.particleLaw (N := N) K f t) m hm)
      (productLaw f t m) ≤ klDiv (General.particleLaw (N := N) K f t) (productLaw f t N) := hs
  have hKLN_fin : klDiv (General.particleLaw (N := N) K f t) (productLaw f t N) ≠ ⊤ := by
    rw [hent]; exact ENNReal.ofReal_ne_top
  have hn1 : 1 ≤ N / m := Nat.div_pos hm hm₁
  have hKLm_fin : klDiv (marginal (General.particleLaw (N := N) K f t) m hm) (productLaw f t m) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (by exact_mod_cast (by omega : N / m ≠ 0))] at hsup
    exact hKLN_fin (top_le_iff.1 hsup)
  haveI : IsProbabilityMeasure (marginal (General.particleLaw (N := N) K f t) m hm) := by
    have hmap : Measurable (fun (Z : Config N) (i : Fin m) => Z (Fin.castLE hm i)) :=
      Measurable.of_eval (fun i => measurable_pi_apply (Fin.castLE hm i))
    exact (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).2 inferInstance
  have hpin := CoulombCutoff.tvDist_le_sqrt_klDiv (marginal (General.particleLaw (N := N) K f t) m hm)
    (productLaw f t m) hKLm_fin
  have htv0 : 0 ≤ tvDist (marginal (General.particleLaw (N := N) K f t) m hm) (productLaw f t m) :=
    tvDist_nonneg
  have hKLm0 : 0 ≤ (klDiv (marginal (General.particleLaw (N := N) K f t) m hm) (productLaw f t m)).toReal :=
    ENNReal.toReal_nonneg
  have htv : (tvDist (marginal (General.particleLaw (N := N) K f t) m hm) (productLaw f t m) / 2) ^ 2 ≤
      (klDiv (marginal (General.particleLaw (N := N) K f t) m hm) (productLaw f t m)).toReal := by
    have hsq := pow_le_pow_left₀ htv0 hpin 2
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) hKLm0)] at hsq
    nlinarith [hsq, hKLm0]
  have hmul : ((N / m : ℕ) : ℝ) * (klDiv (marginal (General.particleLaw (N := N) K f t) m hm)
      (productLaw f t m)).toReal ≤ (klDiv (General.particleLaw (N := N) K f t) (productLaw f t N)).toReal := by
    have h1 := ENNReal.toReal_mono hKLN_fin hsup
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
  have hKLN : (klDiv (General.particleLaw (N := N) K f t) (productLaw f t N)).toReal ≤ 1 * B := by
    rw [hent, ENNReal.toReal_ofReal', one_mul]
    exact max_le hC hB
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm
  have hn1R : (1 : ℝ) ≤ ((N / m : ℕ) : ℝ) := by exact_mod_cast hn1
  have hkey : N < N / m * m + m := Nat.lt_div_mul_add (by omega)
  have hkeyR : (N : ℝ) < ((N / m : ℕ) : ℝ) * m + m := by exact_mod_cast hkey
  have hn : (N : ℝ) / (2 * m) ≤ ((N / m : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have := RepulsiveChaos.FinalProofs.marginal_arith 1 B N m _ _ _ (by norm_num) hB hmR hmN
    (N / m) hn hKLN hmul hKLm0 htv htv0
  rw [mul_one] at this
  exact this

end ChaosF
