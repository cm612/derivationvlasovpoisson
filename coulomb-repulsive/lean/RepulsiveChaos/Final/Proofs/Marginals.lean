module
public import RepulsiveChaos.Final.Proofs.Entropy
public import CoulombCutoff.Infra.Probability.Superadditivity
public import CoulombCutoff.Infra.Probability.Pinsker

@[expose] public section
namespace RepulsiveChaos.FinalProofs
open MeasureTheory InformationTheory Set Filter Topology Classical
open scoped ENNReal

theorem particleLaw_exchangeable (δ σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1)
    (f : ℝ → Phase → ℝ) {N : ℕ} (hN : 1 ≤ N) (t : ℝ)
    (π : Equiv.Perm (Fin N)) :
    (particleLaw (N := N) δ σ f t).map (fun Z i => Z (π i)) = particleLaw (N := N) δ σ f t := by
  have hπm : Measurable (fun (Z : Config N) i => Z (π i)) :=
    Measurable.of_eval (fun i => measurable_pi_apply (π i))
  have hfacts := particleFlow_facts (δ:=δ) (N:=N) hN hσ hσ'
  have hm : Measurable (particleFlow (N:=N) δ σ t) := hfacts.1.comp (measurable_const.prodMk measurable_id)
  have hperm : ((fun (Z : Config N) i => Z (π i)) ∘ particleFlow δ σ t) =
      particleFlow δ σ t ∘ (fun (Z : Config N) i => Z (π i)) := by
    funext Z
    exact (hfacts.2.2.2.2.2.2 t π Z).symm
  haveI : SigmaFinite (CoulombCutoff.initialMeasure (f 0)) := by
    unfold CoulombCutoff.initialMeasure; infer_instance
  unfold particleLaw
  rw [Measure.map_map hπm hm,hperm,← Measure.map_map hm hπm]
  congr 1
  exact CoulombCutoff.pi_map_perm (CoulombCutoff.initialMeasure (f 0)) π

theorem laws_probability (δ σ T pad Cd cd : ℝ) (hσ : 0 < σ) (hσ' : σ < 1)
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cd cd f)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) (m : ℕ) :
    IsProbabilityMeasure (particleLaw (N := N) δ σ f t) ∧ IsProbabilityMeasure (productLaw f t m) :=
  ⟨(particleLaw_density (δ:=δ) hN hσ hσ' hf).2.1 t,productLaw_probability hf ht m⟩

theorem entropy_to_marginals_assembly {δ σ T pad Cdata cdata : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cdata cdata f)
    {N : ℕ} (hN : 1 ≤ N) :
    ∀ t ∈ Icc 0 T, ∀ m : ℕ, ∀ hm₁ : 1 ≤ m, ∀ hm : m ≤ N,
      klDiv (particleLaw (N := N) δ σ f t) (productLaw f t N) < ⊤ ∧
      klDiv (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m) < ⊤ ∧
      (ENNReal.ofReal ((N/m:ℕ):ℝ)) *
        klDiv (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m) ≤
          klDiv (particleLaw (N := N) δ σ f t) (productLaw f t N) ∧
      (tvDist (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m)/2)^2 ≤
        (klDiv (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m)).toReal := by
  intro t ht m hm₁ hm
  have hσ1 : σ < 1 := by linarith
  obtain ⟨hP,hQ⟩ := laws_probability δ σ T pad Cdata cdata hσ hσ1 hf hN ht m
  haveI : IsProbabilityMeasure (particleLaw (N:=N) δ σ f t) := hP
  haveI : IsProbabilityMeasure (productLaw f t m) := hQ
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t (stop_padded hf ht)).1
  let n := N/m
  have hn1 : 1 ≤ n := Nat.div_pos hm hm₁
  have hnm : n*m ≤ N := Nat.div_mul_le_self N m
  have hs := CoulombCutoff.klDiv_marginal_mul_le (markLaw f t) hnm (particleLaw (N:=N) δ σ f t)
    (fun π => particleLaw_exchangeable δ σ hσ hσ1 f hN t π) hm
  have he := (markLaw_facts hf t (stop_padded hf ht)).2
  have hsup : (n:ENNReal)*klDiv (marginal (particleLaw (N:=N) δ σ f t) m hm) (productLaw f t m) ≤
      klDiv (particleLaw (N:=N) δ σ f t) (productLaw f t N) := by
    rw [he m,he N]
    exact hs
  have hent := (entropy_likelihood_identity_assembly hδ hδ' hσ hσ' hf hN t ht).2
  have hfinite : klDiv (particleLaw (N:=N) δ σ f t) (productLaw f t N) < ⊤ := by rw [hent]; exact ENNReal.ofReal_lt_top
  have hfiniteM : klDiv (marginal (particleLaw (N:=N) δ σ f t) m hm) (productLaw f t m) ≠ ⊤ := by
    intro htop
    rw [htop,ENNReal.mul_top (by exact_mod_cast (by omega : n ≠ 0))] at hsup
    exact hfinite.ne (top_le_iff.1 hsup)
  have hmap : Measurable (fun (Z : Config N) (i : Fin m) => Z (Fin.castLE hm i)) :=
    Measurable.of_eval (fun i => measurable_pi_apply (Fin.castLE hm i))
  haveI : IsProbabilityMeasure (marginal (particleLaw (N:=N) δ σ f t) m hm) :=
    (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).2 inferInstance
  have hpin := CoulombCutoff.tvDist_le_sqrt_klDiv (marginal (particleLaw (N:=N) δ σ f t) m hm)
    (productLaw f t m) hfiniteM
  have htv0 : 0 ≤ tvDist (marginal (particleLaw (N:=N) δ σ f t) m hm) (productLaw f t m) := tvDist_nonneg
  have hKL0 : 0 ≤ (klDiv (marginal (particleLaw (N:=N) δ σ f t) m hm) (productLaw f t m)).toReal := ENNReal.toReal_nonneg
  have hsq := pow_le_pow_left₀ htv0 hpin 2
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) hKL0)] at hsq
  refine ⟨hfinite,lt_top_iff_ne_top.mpr hfiniteM,?_,?_⟩
  · simpa only [n, ENNReal.ofReal_natCast] using hsup
  · nlinarith only [hsq,hKL0]

end RepulsiveChaos.FinalProofs
