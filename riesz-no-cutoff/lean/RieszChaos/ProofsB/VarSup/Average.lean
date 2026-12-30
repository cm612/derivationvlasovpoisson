module

public import RieszChaos.ProofsB.VarSup.BlockLaw
public import RieszChaos.ProofsB.VarSup.Posterior

/-! # The supercritical mean affinity from the information estimate

The outer law does not change with N. For any admissible dyadic block one
may freeze all other coordinates, apply the full-particle posterior lemma
with constants uniform in the frozen parameters, then average again.
-/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

variable {ι : Type} {ell : ℕ → ℕ} {α T c C D b Cstar : ℝ}

/-- The product-law affinity, evaluated before resampling the active block. -/
noncomputable def varSupAffinity (S : ∀ N : ℕ, ℝ → Config N → Config N)
    (f : VarSupParameters ell → Phase → ℝ)
    (q : ℕ → ι → ℝ → VarSupParameters ell → Phase → ℝ)
    (N : ℕ) (i : ι) (t : ℝ) (p : VarSupParameters ell) :=
  (measureAffinity (particleLaw (S N) (f p) t) (initialProductLaw (q N i t p) N)).toReal

/-- The family of densities obtained by replacing the j-th parameter. -/
noncomputable def varSupActive (f : VarSupParameters ell → Phase → ℝ)
    (q : ℕ → ι → ℝ → VarSupParameters ell → Phase → ℝ)
    (i : ι) (j : ℕ) (p : VarSupParameters ell) : ParameterizedLaw (ell j) where
  f0 := fun η => f (update p j η)
  qt := fun N t η => q N i t (update p j η)

theorem varSup_resampled_affinity (S : ∀ N : ℕ, ℝ → Config N → Config N)
    (f : VarSupParameters ell → Phase → ℝ)
    (q : ℕ → ι → ℝ → VarSupParameters ell → Phase → ℝ)
    (N : ℕ) (i : ι) (t : ℝ) (p : VarSupParameters ell) (j : ℕ) (η : ParameterSpace (ell j)) :
    varSupAffinity S f q N i t (update p j η) =
      (posteriorPointwiseAffinity (le_refl N) (S N) (varSupActive f q i j p) t η).toReal := by
  have h : (fun Z : Config N => fun k : Fin N => Z (Fin.castLE le_rfl k)) = id := by
    funext Z k
    rfl
  unfold posteriorPointwiseAffinity posteriorF marginalLaw firstKMarginal
  rw [h, Measure.map_id]
  rfl

/-- Analytic inputs on doubled parameter boxes. The density family, spectral
bounds and derivative constants are all chosen before N, the reference,
the time and the inactive parameters. -/
def VarSupInformation (α T c C D b Cstar : ℝ) (m₀ : ℕ)
    (f : VarSupParameters ell → Phase → ℝ)
    (q : ℕ → ι → ℝ → VarSupParameters ell → Phase → ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, 1 ≤ j → m₀ ≤ 2^j →
    ((2^j : ℕ) : ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) →
    (N:ℝ)^(-(1:ℝ)/100) ≤ varSupAmplitude D j →
    (ell j:ℝ) ≤ C * ((2^j : ℕ) : ℝ)^6 ∧
    ∀ i, ∀ t ∈ Icc (T/2) T, ∀ p, VarSupBox ell D p →
      let L := varSupActive f q i j p
      let a := varSupAmplitude D j
      FisherSpectralBounds L a N t c C ∧ PosteriorDerivativeBounds L a N t (2^j) Cstar ∧
      PosteriorDensityAssumptions L a N t ∧
      ∀ η ∈ doubledParameterBox a (ell j),
        b * ((2^j : ℕ) : ℝ)^(2*(α-2)) ≤ posteriorFullHSSq L a N t η

set_option maxHeartbeats 450000 in
theorem varSup_average (S : ∀ N : ℕ, ℝ → Config N → Config N)
    (f : VarSupParameters ell → Phase → ℝ)
    (q : ℕ → ι → ℝ → VarSupParameters ell → Phase → ℝ)
    (m₀ : ℕ) (hα : 2 < α) (hT : 0 < T)
    (hc : 0 < c) (hC : 0 < C) (hb : 0 < b) (hCs : 0 < Cstar)
    (hS : ∀ N, 2 ≤ N → IsRieszParticleFlow α (S N))
    (hm : ∀ N, 2 ≤ N → ∀ i, ∀ t ∈ Icc (T/2) T, Measurable (varSupAffinity S f q N i t))
    (hI : VarSupInformation α T c C D b Cstar m₀ f q) :
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ i, ∀ t ∈ Icc (T/2) T,
      (∫⁻ p, ENNReal.ofReal (varSupAffinity S f q N i t p) ∂varSupLaw ell D) ≤
        ENNReal.ofReal (2 * Real.exp (-B * varSupThreshold d N)) := by
  obtain ⟨d,hd,hblock⟩ := varSup_block hα D m₀
  obtain ⟨k,hk,hpost⟩ := varSup_posterior (postα := α) c C hc hC
  obtain ⟨ρ,hρ,htend,hpost'⟩ := hpost Cstar hCs
  refine ⟨d,k*b,hd,mul_pos hk hb,?_⟩
  filter_upwards [hblock,hI,htend.eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop 2] with N hj hi hr hN
  obtain ⟨j,hj1,hm2,hm₀,hmN,ha,hscale⟩ := hj
  obtain ⟨hell,hdata⟩ := hi j hj1 hm₀ hmN ha
  intro i t ht
  apply varSup_law_bound ell D j _ (hm N hN i t ht)
  intro p hp
  let L := varSupActive f q i j p
  let a := varSupAmplitude D j
  obtain ⟨hspec,hder,hden,hgap⟩ := hdata i t ht p hp
  have hlow := varSup_posterior_lower (varSup_amplitude_pos D j).le hb hscale hgap
  have hp1 : (1/2:ℝ) ≤ posteriorP N N := by rw [posteriorP_self_of_pos (by omega)]; norm_num
  have hq := (hpost' N (2^j) (ell j) N a t L (S N) le_rfl hm2 hmN hell ha
    (by linarith [ht.1]) hp1 hspec hder hden (hS N hN)).2 rfl
  refine le_trans (b := posteriorAveragedAffinity (le_refl N) (S N) L a t) ?_ (hq.trans ?_)
  · apply lintegral_mono
    intro η
    simp only [varSup_resampled_affinity]
    exact ENNReal.ofReal_toReal_le
  · apply ENNReal.ofReal_le_ofReal
    have hr' : ρ N < 1 := hr
    apply mul_le_mul (by linarith : 1 + ρ N ≤ 2) _ (Real.exp_pos _).le (by norm_num)
    apply Real.exp_le_exp.mpr
    change b * varSupThreshold d N ≤ posteriorFullInfExponent L a N t at hlow
    nlinarith [mul_le_mul_of_nonneg_left hlow hk.le]

end RieszChaos.ProofsB
