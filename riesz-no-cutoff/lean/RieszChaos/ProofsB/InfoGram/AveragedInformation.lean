module

public import RieszChaos.ProofsB.InfoGram.Average
public import RieszChaos.ProofsB.InfoGram.GapMixture
public import RieszChaos.ProofsB.InfoGram.SpectralMixture

/-! # Averaged affinity from the unmixed transported gap and mixture cost -/

@[expose] public section
namespace RieszChaos
open Set Filter
open scoped ENNReal Topology

/-- The exact posterior conclusion ( (1+o(1))m^{-bL^2t}) follows from
the unmixed transported score matrix, with the optional mixture absorbed
at the same posterior-scale values of (m). -/
theorem infoGram_average_with_mixture (c C cI K CM L : ℝ)
    (hc : 0 < c) (hC : 0 < C) (hcI : 0 < cI) (hK : 0 ≤ K) (hCM : 0 ≤ CM)
    (hL : 0 < L) :
    ∃ b : ℝ, 0 < b ∧ ∀ Cstar : ℝ, 0 < Cstar →
    ∃ (ρ : ℕ → ℝ) (N₀ : ℕ), (∀ N, 0 ≤ ρ N) ∧ Tendsto ρ atTop (𝓝 0) ∧
      ∀ (N m ell : ℕ) (a t : ℝ) (D : ParameterizedLaw ell) (S : ℝ → Config N → Config N),
      N₀ ≤ N → 2 ≤ m → (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) →
      (ell:ℝ) ≤ K*(m:ℝ)^6 → (ell:ℝ) ≤ (C+c/2)*(m:ℝ)^6 →
      (N:ℝ)^(-(1:ℝ)/100) ≤ a → ((Real.log m)^2)⁻¹ ≤ t →
      PosteriorDerivativeBounds D a N t m Cstar → PosteriorDensityAssumptions D a N t →
      IsRieszParticleFlow 2 S →
      ∀ H : ParameterSpace ell → Matrix (Fin ell) (Fin ell) ℝ,
        (∀ η ∈ doubledParameterBox a ell,
          matrixSpectralBounds c C (fisherInitial D a η) ∧ matrixSpectralBounds c C (H η)) →
        (∀ η ∈ doubledParameterBox a ell, ∀ i j,
          |fisherTime D a N t η i j-H η i j| ≤ CM*(m:ℝ)^18/N) →
        (∀ η ∈ doubledParameterBox a ell,
          cI*L^2*t*Real.log m ≤ matrixHSSq (H η-fisherInitial D a η)) →
        posteriorAveragedAffinity (le_refl N) S D a t ≤
          ENNReal.ofReal ((1+ρ N)*(m:ℝ)^(-(b*L^2*t))) := by
  obtain ⟨b,hb,H⟩ := infoGram_average_of_gap (c/2) (C+c/2) (by positivity) (by positivity)
  refine ⟨b*(cI/4),by positivity,?_⟩
  intro Cstar hCstar
  obtain ⟨ρ,hρ,hρ',HA⟩ := H Cstar hCstar
  obtain ⟨n,hn⟩ := infoGram_mixture_gap_budget (K*CM) cI L hcI hL
  let A := 2*K*CM/c
  refine ⟨ρ,n+⌈A^2⌉₊+1,hρ,hρ',?_⟩
  intro N m ell a t D S hN hm hmN hdim hdim' ha ht hDer hDensity hS U hSpec hDiff hInfo
  have hNp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmR : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have ht₀ : 0 < t := (inv_pos.mpr (sq_pos_of_pos (Real.log_pos hmR))).trans_le ht
  have hcost (η) (hη : η ∈ doubledParameterBox a ell) :
      matrixHSSq (fisherTime D a N t η-U η) ≤ (K*CM*(m:ℝ)^24/N)^2 :=
    infoGram_mixture_HS_bound _ _ K CM m N hK hCM (Nat.cast_nonneg _) hNp hdim (hDiff η hη)
  have hgap (η) (hη : η ∈ doubledParameterBox a ell) :
      (cI/4)*L^2*t*Real.log m ≤ posteriorFullHSSq D a N t η := by
    have he : (fisherTime D a N t η-fisherInitial D a η) - (U η-fisherInitial D a η) =
        fisherTime D a N t η-U η := by ext i j; simp only [Matrix.sub_apply]; ring
    have hB := (hcost η hη).trans (hn N (by omega) m hm hmN t ht)
    have h' := infoGram_gap_stable
      (fisherTime D a N t η-fisherInitial D a η) (U η-fisherInitial D a η)
      (cI*L^2*t*Real.log m) (hInfo η hη) (by rw [he]; exact hB)
    unfold posteriorFullHSSq
    convert h' using 1 <;> ring
  -- Spectral bounds need only a smaller power than the information comparison.
  have hM' : (m:ℝ)^24 ≤ (N:ℝ)^(1/2:ℝ) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg m) hmN 24
    rw [← Real.rpow_mul_natCast hNp.le] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num : (1:ℝ)/10000*24 ≤ 1/2))
  have hA : A^2 ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈A^2⌉₊ ≤ N by omega))
  have hSpecMix : FisherSpectralBounds D a N t (c/2) (C+c/2) := by
    intro η hη
    obtain ⟨h₁,h₂⟩ := hSpec η hη
    refine ⟨?_,infoGram_spectral_hs_stable (fisherTime D a N t η) (U η) hc h₂ ?_⟩
    · constructor
      · intro v
        rw [matrixQuad_smul_one]
        exact (mul_le_mul_of_nonneg_right (show c/2 ≤ c by linarith)
          (Finset.sum_nonneg fun i _ => sq_nonneg (v i))).trans
          (by simpa only [matrixQuad_smul_one] using h₁.1 v)
      · intro v
        rw [matrixQuad_smul_one]
        exact (show matrixQuad (fisherInitial D a η) v ≤ C*∑ i,(v i)^2 by
          simpa only [matrixQuad_smul_one] using h₁.2 v).trans
            (mul_le_mul_of_nonneg_right (show C ≤ C+c/2 by linarith)
              (Finset.sum_nonneg fun i _ => sq_nonneg (v i)))
    · refine (hcost η hη).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      apply (div_le_iff₀ hNp).mpr
      have hNhalf : (N:ℝ)^(1/2:ℝ) * (N:ℝ)^(1/2:ℝ) = N := by
        rw [← Real.rpow_add hNp]
        norm_num
      have hAsq : A ≤ (N:ℝ)^(1/2:ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.le_sqrt (by dsimp [A]; positivity) hNp.le).mpr hA
      have hAc : K*CM ≤ (N:ℝ)^(1/2:ℝ)*(c/2) := by
        dsimp [A] at hAsq
        have HH := (div_le_iff₀ hc).mp hAsq
        nlinarith
      calc
        _ ≤ ((N:ℝ)^(1/2:ℝ)*(c/2))*((N:ℝ)^(1/2:ℝ)) := mul_le_mul hAc hM'
          (by positivity) (by positivity)
        _ = _ := by rw [mul_right_comm, hNhalf,mul_comm]
  have Haux := HA N m ell a t ((cI/4)*L^2*t*Real.log m) D S (by omega) hm hmN hdim' ha
    ht₀ hSpecMix hDer hDensity hS hgap
  refine Haux.trans_eq ?_
  rw [Real.rpow_def_of_pos (by linarith : 0 < (m:ℝ))]
  congr 3
  ring

end RieszChaos
