module

public import RieszChaos.ProofsB.VarSup.GridSpectral
public import RieszChaos.ProofsB.VarSup.LocalSmall
public import RieszChaos.ProofsB.VarSup.MixtureScale

/-! # The short-time spectral bounds and squared information gap together -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Metric Filter

theorem varSup_spectral_widen {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {c C d D : ℝ} (h : matrixSpectralBounds c C A) (hl : d ≤ c) (hu : C ≤ D) :
    matrixSpectralBounds d D A := by
  constructor
  · intro v
    refine le_trans ?_ (h.1 v)
    rw [matrixQuad_smul_one, matrixQuad_smul_one]
    exact mul_le_mul_of_nonneg_right hl (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · intro v
    refine (h.2 v).trans ?_
    rw [matrixQuad_smul_one, matrixQuad_smul_one]
    exact mul_le_mul_of_nonneg_right hu (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The mesh and population thresholds are uniform over all profiles.
The time Gram entry tolerance covers both the pure and mixed reference. -/
theorem varSup_grid_gap {α κ : ℝ} (hα : 2 < α ∧ α < 3) (hκ : 0 < κ+1)
    (L H E S : ℝ) (hL : 0 ≤ L) (hH : 0 ≤ H) (hE : 0 ≤ E) (hS : 0 ≤ S) :
    ∃ δ ∈ Ioc 0 (κ+1), ∀ (d : VarSupDirections) (B c F T Q : ℝ),
    1 ≤ B → 0 < c → 0 < F → T ∈ Ioc 0 δ → 0 ≤ Q →
    ∃ a C g : ℝ, 0 < a ∧ 0 < C ∧ 0 < g ∧ ∃ m₀ : ℕ,
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, m₀ ≤ m → 1 ≤ m → (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) →
    ∀ {f : ℝ → Phase → ℝ} [IsFiniteMeasure (vlasovMeasure f 0)]
      (D : LinearisedPropagatorData α κ f), VarSupLocal α κ L H E S f →
    ∀ t ∈ Icc (T/2) T, VarSupWindow d α t E S B c F f D.Φ →
    (∀ z ∈ closedBall (0 : Phase) (2*10+7), c ≤ f 0 z) →
    ∀ A : Matrix (Fin (varSupDim m)) (Fin (varSupDim m)) ℝ,
    let v := varSupGridLp (vlasovMeasure f 0) m
    (∀ i j, |A i j - varSupGram (fun i => D.Ufam t 0 (v i)) i j| ≤ Q*(m:ℝ)^18/N) →
      matrixSpectralBounds a C (varSupGram v) ∧ matrixSpectralBounds a C A ∧
      g*(m:ℝ)^(2*(α-2)) ≤ matrixHSSq (A - varSupGram v) := by
  obtain ⟨δ₁,h₁,hgap⟩ := varSup_local_gap hα hκ L H E S hL hH hE hS
  obtain ⟨δ₂,h₂,hsmall⟩ := varSup_local_small hα hκ L H E S hL hH hE hS
  refine ⟨min δ₁ δ₂,⟨lt_min h₁.1 h₂.1,(min_le_left _ _).trans h₁.2⟩,?_⟩
  intro d B c F T Q hB hc hF hT hQ
  let r := c*((1/2:ℝ)^3*varSupW)^2*(c*varSupW^2/4096)
  let M := F*varSupW^2
  have hW := varSupW_pos
  have hr : 0 < r := by unfold r; positivity
  have hM : 0 < M := by unfold M; positivity
  let ε := (r/4/2)^2
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨ht₁,ht₂⟩ := le_min_iff.mp hT.2
  obtain ⟨g,hg,m₀,hg'⟩ := hgap d B c F T M ε hB hc hF ⟨hT.1,ht₁⟩ hM.le
  refine ⟨r/4/2,9*M/4+r/4/2,g,by positivity,by positivity,hg,m₀,?_⟩
  filter_upwards [varSup_mixture_scale ((2*10+5)^6) Q (by norm_num) hQ ε hε] with N hN
  intro m hm hm1 hscale f inst D hf t ht hw hlow A v hA
  let := hf.prob
  have hU := hsmall hf D t ⟨hw.ht.1.le,ht.2.trans ht₂⟩
  obtain ⟨hinit,hprop⟩ := varSup_grid_spectral hm1 hc hF hlow hw.high (D.Ufam t 0) hU
  have hdim : (varSupDim m:ℝ) ≤ (2*10+5)^6*(m:ℝ)^6 := (varSup_sites_spec hm1).2.2.2
  have hclose := hN m hscale hdim A _ hA
  refine ⟨varSup_spectral_widen hinit ?_ ?_,?_,?_⟩
  · change r/4/2 ≤ r
    linarith
  · change M ≤ 9*M/4+r/4/2
    linarith
  · exact varSup_spectral_hs_stable A _ (show 0 < r/4 by positivity) hprop hclose
  · exact hg' m hm hm1 D hf t ht hw
      (fun z hz => hlow z (closedBall_subset_closedBall (by norm_num) hz)) A hinit.2 hclose

end RieszChaos.ProofsB
