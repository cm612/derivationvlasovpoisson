module

public import RieszChaos.ProofsB.Cut.CoulMixtureClosure
public import RieszChaos.ProofsB.Cut.MixGrowth
public import RieszChaos.ProofsB.Cut.MixSliceData
public import RieszChaos.ProofsB.Cut.MixTrial
public import RieszChaos.ProofsB.Cut.CoulSymbolBare
public import RieszChaos.ProofsB.IndGClos

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set MeasureTheory

/-- On the configuration space of no particle every function is a constant, hence integrable
for a finite measure. -/
theorem coul_config_zero_integrable {μ : Measure (Config 0)} [IsFiniteMeasure μ]
    (g : Config 0 → ℝ) : Integrable g μ :=
  (integrable_const (g default)).congr (ae_of_all _ fun _ => congrArg g (Subsingleton.elim _ _))

/-- For the score of the law the two forms of the Coulomb conclusion agree. For no particle the
configuration space is one point and both kernels have pair average zero. -/
theorem cut_coul_family_of_score_trial (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hα : D.α = 2) (h : cut_coulomb_symbol_family_at D) : cut_coulomb_family_at D.T D.F D.S := by
  unfold cut_coulomb_symbol_family_at at h
  unfold cut_coulomb_family_at
  obtain ⟨P, hPm, hPt, hPb, hInt, hErr⟩ := h
  have hkey : ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, cut_coul_mix_bare D N s =
      bKernel (linearisedKernel 2 (D.F N)) s := fun N hN s hs =>
    cut_coul_symbol_bare_score D hm (cut_mix_centring D hm) ha hα hN hs
  have hcongr : ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T,
      microCoulombError D.T (D.F N) (D.S N) (P N) (bKernel (linearisedKernel 2 (D.F N))) s =
      microCoulombError D.T (D.F N) (D.S N) (P N) (cut_coul_mix_bare D N) s := by
    intro N hN s hs
    unfold microCoulombError
    rw [hkey N hN s hs]
  refine ⟨P, hPm, hPt, hPb, ?_, ?_⟩
  · intro N s hs
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have : IsFiniteMeasure (productLaw (D.F 0) s 0) := by
        rw [productLaw_eq_pi, Measure.pi_of_empty]
        infer_instance
      exact ⟨coul_config_zero_integrable _, coul_config_zero_integrable _⟩
    · exact indg_microIntegrable_congr
        (fun z z' => congrFun (congrFun (hkey N hN s hs) z) z') (hInt N hN s hs)
  · intro ε hε
    obtain ⟨C, hC, H⟩ := hErr ε hε
    refine ⟨C, hC, ?_⟩
    filter_upwards [H, eventually_ge_atTop 1] with N hH hN
    intro s hs
    rw [hcongr N hN s hs]
    exact hH s hs

/-- The family-law midpoint estimates are the remaining Coulomb input
for the independently transported mixture. -/
theorem cut_E8c_mixture_of_midpoint (hmid : cut_coul_mixture_midpoint)
    (h8a : cut_E8a) (h8b : cut_E8b) : cut_E8c_mixture := by
  intro T F hT g Φ hm hΦ S hS
  obtain ⟨χ,hχ⟩ := exists_smoothCutoff
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  obtain ⟨D,hDα,hDT,_,_,hDF,_,hDr,hDS,hm,ha⟩ :=
    cut_mix_trial hα hT hm hΦ hχ (row := scalesRowCoulomb) (Or.inr rfl)
      (by norm_num [scalesRowCoulomb]) hS
  have hScore : ∀ ε : ℝ, 0 < ε → ∃ L ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ z, ‖D.a N s z‖ ≤ L*(N:ℝ)^ε := by
    intro ε hε
    obtain ⟨L,hL,H⟩ := cut_mix_score_growth D hm (Or.inl ha) hε
    exact ⟨L,hL,H.mono fun _ H s hs => (H s (profileTimeInterval_subset hs)).1⟩
  have h := cut_coul_family_of_score_trial D hm ha hDα
    (cut_coul_family_of_midpoint_trial D hm (Or.inl ha) hDα hDr hScore hmid h8a h8b)
  simpa only [hDT,hDF,hDS] using h

theorem cut_E8c_of_family_midpoint (hmid : cut_coul_mixture_midpoint)
    (h8a : cut_E8a) (h8b : cut_E8b) : cut_E8c :=
  cut_E8c_of_mixture (cut_E8c_mixture_of_midpoint hmid h8a h8b) h8a h8b

end RieszChaos.ProofsB
