module

public import RieszChaos.ProofsB.VarSup.Average
public import RieszChaos.ProofsB.VarSup.Event
public import RieszChaos.ProofsB.VarSup.Domination

/-! # Selection of one datum for both reference laws -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter Set
open scoped ENNReal

variable {ι : Type} [Finite ι] {ell : ℕ → ℕ} {α T c C D b Cstar : ℝ}

noncomputable def varSupEvent (S : ∀ N : ℕ, ℝ → Config N → Config N)
    (f : VarSupParameters ell → Phase → ℝ)
    (q : ℕ → ι → ℝ → VarSupParameters ell → Phase → ℝ)
    (N : ℕ) (i : ι) (t : ℝ) (p : VarSupParameters ell) (u : ℝ) : ℝ :=
  let F := particleLaw (S N) (f p) t
  let Q := initialProductLaw (q N i t p) N
  F.real {z | Real.log ((F.rnDeriv Q z).toReal) ≤ u}

/-- Given regularity and the information gap, select the same parameter
for every large particle number, reference choice and observation time.
The modulus constant may depend on the parameter. -/
theorem varSup_conclusion (S : ∀ N : ℕ, ℝ → Config N → Config N)
    (f : VarSupParameters ell → Phase → ℝ)
    (q : ℕ → ι → ℝ → VarSupParameters ell → Phase → ℝ)
    (m₀ : ℕ) (hα : 2 < α) (hT : 0 < T)
    (hc : 0 < c) (hC : 0 < C) (hb : 0 < b) (hCs : 0 < Cstar)
    (hS : ∀ N, 2 ≤ N → IsRieszParticleFlow α (S N))
    (hf : ∀ p, VarSupBox ell D p → IsPositiveProbabilityDensity (f p) ∧ Measurable (f p))
    (hq : ∀ p, VarSupBox ell D p → ∀ N, 2 ≤ N → ∀ i, ∀ t ∈ Icc (T/2) T,
      IsPositiveProbabilityDensity (q N i t p) ∧ Measurable (q N i t p))
    (hm : ∀ N, 2 ≤ N → ∀ i, ∀ t ∈ Icc (T/2) T, Measurable (varSupAffinity S f q N i t))
    (hmod : ∀ p, VarSupBox ell D p → ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N → ∀ i,
      ∀ t ∈ Icc (T/2) T, ∀ s ∈ Icc (T/2) T,
        |varSupAffinity S f q N i t p - varSupAffinity S f q N i s p| ≤
          K * Real.sqrt (N * |t-s|))
    (hI : VarSupInformation α T c C D b Cstar m₀ f q) :
    ∃ (r K : ℝ) (p : VarSupParameters ell) (N₀ : ℕ), 0 < r ∧ 0 < K ∧ 2 ≤ N₀ ∧
      VarSupBox ell D p ∧ ∀ N : ℕ, N₀ ≤ N → ∀ i,
        (⨆ t : Icc (T/2) T, varSupEvent S f q N i t.1 p (varSupThreshold r N)) ≤
          K * Real.exp (-varSupThreshold r N) := by
  let := varSup_law_prob ell D
  obtain ⟨d,B,hd,hB,hmean⟩ := varSup_average S f q m₀ hα hT hc hC hb hCs hS hm hI
  have hmean' : ∀ᶠ N : ℕ in atTop, ∀ i, ∀ t ∈ Icc (T/2) T,
      (∫⁻ p, ENNReal.ofReal (varSupAffinity S f q N i t p) ∂varSupLaw ell D) ≤
        ENNReal.ofReal (2 * Real.exp (-B*varSupThreshold d N)) ∧
      Measurable (varSupAffinity S f q N i t) := by
    filter_upwards [hmean, eventually_ge_atTop 2] with N h hN
    exact fun i t ht => ⟨h i t ht, hm N hN i t ht⟩
  have he (p) (hp : VarSupBox ell D p) (N) (hN : 2 ≤ N) (i) (t) (ht : t ∈ Icc (T/2) T) (u) :
      varSupEvent S f q N i t p u ≤ Real.exp (u/2) * varSupAffinity S f q N i t p := by
    obtain ⟨hfp,hfm⟩ := hf p hp
    obtain ⟨hqp,hqm⟩ := hq p hp N hN i t ht
    let : IsProbabilityMeasure (particleLaw (S N) (f p) t) :=
      isProbabilityMeasure_particleLaw
        (isProbabilityMeasure_initialProductLaw (isProbabilityMeasure_oneParticleMeasure_of_density hfp)) _ _
    let : IsProbabilityMeasure (initialProductLaw (q N i t p) N) :=
      isProbabilityMeasure_initialProductLaw (isProbabilityMeasure_oneParticleMeasure_of_density hqp)
    exact varSup_event _ _ (varSup_domination (hS N hN) hfp hqp hfm hqm t) u
  obtain ⟨K,p,N₀,hK,hN,hp,H⟩ := varSup_select (varSupLaw ell D) (VarSupBox ell D)
    (varSup_law_box ell D) (varSupAffinity S f q) (varSupEvent S f q)
    hT (half_pos hd) (half_lt_self hd) (by norm_num : (0:ℝ)<2) hB hmean' hmod he
  exact ⟨d/2,K,p,N₀,half_pos hd,hK,hN,hp,H⟩

end RieszChaos.ProofsB
