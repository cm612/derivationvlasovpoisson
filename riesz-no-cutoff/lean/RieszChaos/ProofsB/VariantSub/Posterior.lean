module

public import RieszChaos.ProofsB.VariantSub.PosteriorLarge

/-! # Posterior estimates for a general Riesz flow

Adapted from the corresponding posterior lemmas in Information and Proofs.
Only the measurable, volume-preserving flow and its inverse are used.
-/

/-! The Team C posterior argument, with its precise flow interface valid also for positive cutoff radii. -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Matrix Proofs
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder Topology



set_option maxHeartbeats 550000 in
theorem variantSub_posterior :
    ∀ (c C : ℝ), 0 < c → 0 < C →
      ∃ c' : ℝ, 0 < c' ∧
        ∀ Cstar : ℝ, 0 < Cstar →
          ∃ ρ : ℕ → ℝ,
            (∀ N : ℕ, 0 ≤ ρ N) ∧
            Tendsto ρ atTop (𝓝 0) ∧
            ∀ (N m ell k : ℕ) (a t : ℝ)
              (D : ParameterizedLaw ell)
              (S : ℝ → Config N → Config N) (hk : k ≤ N),
              2 ≤ m →
              (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10000) →
              (ell : ℝ) ≤ C * (m : ℝ) ^ 6 →
              (N : ℝ) ^ (-(1 : ℝ) / 100) ≤ a →
              0 < t →
              (1 / 2 : ℝ) ≤ posteriorP N k →
              FisherSpectralBounds D a N t c C →
              PosteriorDerivativeBounds D a N t m Cstar →
              PosteriorDensityAssumptions D a N t →
              VariantPosteriorFlow S →
              posteriorAveragedAffinity hk S D a t ≤
                ENNReal.ofReal
                  ((1 + ρ N) *
                    Real.exp (-c' * posteriorInfExponent D a N k t)) ∧
              (k = N →
                posteriorAveragedAffinity hk S D a t ≤
                  ENNReal.ofReal
                    ((1 + ρ N) *
                      Real.exp (-c' * posteriorFullInfExponent D a N t))) := by
  intro c C hc hC
  let cp := posterior_cprime c C
  have hcp : 0<cp := by unfold cp posterior_cprime; positivity
  refine ⟨cp,hcp,?_⟩
  intro Cstar hCs
  obtain ⟨N₀,H⟩ := variantSub_posterior_largeN c C Cstar hc hC hCs
  let F := fun N : ℕ => pr_R C (N:ℝ)*(pr_T (N:ℝ)+pr_error (N:ℝ))
  let ρ := fun N : ℕ => if N₀≤N then max 0 (F N-1)
    else Real.exp (cp*4*C^3*(N:ℝ)^((1:ℝ)/1000))
  refine ⟨ρ,?_,?_,?_⟩
  · intro N
    dsimp [ρ]; split <;> positivity
  · have hF := posterior_factor_tendsto_one C
    have hmax : Tendsto (fun N : ℕ => max 0 (F N-1)) atTop (𝓝 0) := by
      have hh := hF.sub_const 1
      have hh' : Tendsto (fun N : ℕ => F N-1) atTop (𝓝 0) := by simpa using hh
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).max hh'
    apply hmax.congr'
    filter_upwards [eventually_ge_atTop N₀] with N hN
    simp [ρ,hN]
  · intro N m ell k a t D S hk hm hmN hell ha ht hp hspec hder hD hS
    by_cases hlarge : N₀≤N
    · have hρ : F N≤1+ρ N := by
        dsimp [ρ]; rw [if_pos hlarge]; linarith [le_max_right 0 (F N-1)]
      constructor
      · have hh := H N m ell k a t D S hk hlarge hm hmN hell ha ht hp hspec hder hD hS true (by simp)
        refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_right hρ (Real.exp_pos _).le
      · intro hkN
        have hh := H N m ell k a t D S hk hlarge hm hmN hell ha ht hp hspec hder hD hS false (fun _ => hkN)
        refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_right hρ (Real.exp_pos _).le
    · have hN := N_pos_of_scale hm hmN
      have hn : 1≤(N:ℝ) := by exact_mod_cast hN
      have ha' := a_pos_of_scale hm hmN ha
      have h1 := posteriorAveragedAffinity_le_one (hk := hk) (S := S) (D := D) ha' hD
      have hupper := posterior_exponent_upper D a t c C hc hC ha'.le hN hk hp hspec
      obtain ⟨_,_,_,_,hell'⟩ := posterior_m_ell_bounds (N:ℝ) m ell C hn (by positivity) hC.le hmN hell
      have hU : (ell:ℝ)*(2*C)^2≤4*C^3*(N:ℝ)^((1:ℝ)/1000) := by
        calc
          _ ≤ (C*(N:ℝ)^((1:ℝ)/1000))*(2*C)^2 := by gcongr
          _ = _ := by ring
      have hsmall (e : ℝ) (he : e≤4*C^3*(N:ℝ)^((1:ℝ)/1000)) :
          posteriorAveragedAffinity hk S D a t≤ENNReal.ofReal ((1+ρ N)*Real.exp (-cp*e)) := by
        refine h1.trans ?_
        rw [←ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have hh : Real.exp (cp*e)≤1+ρ N := by
          dsimp [ρ]; rw [if_neg hlarge]
          have h : Real.exp (cp*e)≤Real.exp (cp*4*C^3*(N:ℝ)^((1:ℝ)/1000)) := by
            apply Real.exp_le_exp.mpr
            nlinarith [mul_le_mul_of_nonneg_left he hcp.le]
          linarith
        calc
          1 = Real.exp (cp*e)*Real.exp (-cp*e) := by rw [←Real.exp_add]; ring_nf; simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
      exact ⟨hsmall _ (hupper.1.trans hU),fun _ => hsmall _ (hupper.2.trans hU)⟩

end RieszChaos.ProofsB
