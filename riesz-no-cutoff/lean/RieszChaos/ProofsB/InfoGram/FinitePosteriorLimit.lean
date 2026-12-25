module

public import RieszChaos.ProofsB.InfoGram.FullFisherLimitTransfer
public import RieszChaos.ProofsB.VariantSub.FixedBlockFisherContinuity

/-! # Smooth approximation of a fixed finite active block preserves the posterior gap -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 850000 in
theorem fixed_finite_posterior_limit {ell m N : ℕ} {a t c C G Cs : ℝ}
    (ha : 0<a) (hc : 0<c) (hG : 0<G) (hCs : 0≤Cs)
    (P : ℕ→ParameterizedLaw ell) (Q : ParameterizedLaw ell)
    (hqD : PosteriorDerivativeBounds Q a N t m Cs)
    (hqA : PosteriorDensityAssumptions Q a N t)
    (hp : ∀ᶠ n in atTop,
      FisherSpectralBounds (P n) a N t c C ∧
      (∀ η∈doubledParameterBox a ell,G≤posteriorFullHSSq (P n) a N t η) ∧
      PosteriorDerivativeBounds (P n) a N t m Cs ∧ PosteriorDensityAssumptions (P n) a N t)
    (hLog : ∀ ε>0,∀ᶠ n in atTop,∀ η∈doubledParameterBox a ell,∀ z,
      |Real.log (Q.f0 η z)-Real.log ((P n).f0 η z)| ≤ ε ∧
      |Real.log (Q.qt N t η z)-Real.log ((P n).qt N t η z)| ≤ ε) :
    FisherSpectralBounds Q a N t (c/2) (C+c/2) ∧
    ∀ η∈doubledParameterBox a ell,G/4≤posteriorFullHSSq Q a N t η := by
  let b := min ((c/2)^2) (G/16)
  let δ := Real.sqrt b/((ell:ℝ)+1)
  have hb : 0<b := lt_min (by positivity) (by positivity)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hBudget : (ell:ℝ)^2*δ^2≤b := by
    have h : (ell:ℝ)*δ≤Real.sqrt b := by
      dsimp [δ]
      rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0<(ell:ℝ)+1)]
      nlinarith [Real.sqrt_nonneg b]
    have h' := pow_le_pow_left₀ (show 0≤(ell:ℝ)*δ by positivity) h 2
    rwa [mul_pow,Real.sq_sqrt hb.le] at h'
  obtain ⟨ε,hε,H⟩ := variant_fixed_block_fisher_continuity (ell:=ell) (m:=m) ha hCs hδ
  obtain ⟨n,⟨hs,hg,hd,hh⟩,hLn⟩ := (hp.and (hLog ε hε)).exists
  refine fixed_full_fisher_small_error hc hG.le (P n) Q hs hg ?_
  intro η hη
  have h₀ := H Q.f0 (P n).f0 hqD.1 hd.1 hqA.1 hh.1 hqA.2.2.2.2.1 hh.2.2.2.2.1
    (fun ξ hξ z=>(hLn ξ hξ z).1) η hη
  have h₁ := H (Q.qt N t) ((P n).qt N t) hqD.2 hd.2 hqA.2.1 hh.2.1 hqA.2.2.2.2.2 hh.2.2.2.2.2
    (fun ξ hξ z=>(hLn ξ hξ z).2) η hη
  have HS (X Y : Matrix (Fin ell) (Fin ell) ℝ) (h : ∀ i j,|X i j-Y i j|≤δ) :
      matrixHSSq (X-Y) ≤ b := by
    refine le_trans ?_ hBudget
    unfold matrixHSSq
    calc
      _ ≤ ∑ i : Fin ell,∑ j : Fin ell,δ^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        simpa only [Matrix.sub_apply,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
      _ = _ := by simp; ring
  exact ⟨HS _ _ h₀,HS _ _ h₁⟩

end RieszChaos.ProofsB
