module
public import RieszChaos.ProofsB.Cut.SwcMixCases
public import RieszChaos.ProofsB.Cut.SymbolMidTrim
public import RieszChaos.ProofsB.Cut.SymbolFinal
public import RieszChaos.ProofsB.Cut.PathTreePair
public import RieszChaos.ProofsB.Cut.PathE2
public import RieszChaos.ProofsB.Cut.PathE7
public import RieszChaos.ProofsB.Cut.PathE4
public import RieszChaos.ProofsB.Cut.ChargeCases
public import RieszChaos.ProofsB.Cut.CoulCases
public import RieszChaos.ProofsB.Cut.PathConsequences
public import RieszChaos.ProofsB.Cut.PathSource

public import RieszChaos.ProofsB.Cut.SignedUniform
public import RieszChaos.ProofsB.Cut.RowCases
public import RieszChaos.ProofsB.Cut.SwitchAssembly
public import RieszChaos.ProofsB.Cut.SwcOrdinaryE3
public import RieszChaos.ProofsB.Cut.VisitAssembly
public import RieszChaos.ProofsB.Cut.PairAssembly
public import RieszChaos.ProofsB.Cut.TreeCases
public import RieszChaos.ProofsB.Cut.VisitCases
public import RieszChaos.ProofsB.Cut.RepCases
public import RieszChaos.ProofsB.Cut.TriAll
public import RieszChaos.ProofsB.Cut.ForestCases
public import RieszChaos.ProofsB.Cut.TreeRepOrdinary
public import RieszChaos.ProofsB.Cut.DiscardMixtureCases
public import RieszChaos.ProofsB.Cut.SourceCases
public import RieszChaos.ProofsB.Cut.MovingTransport
public import RieszChaos.ProofsB.Cut.TrpE5

@[expose] public section
namespace RieszChaos.ProofsB
open Filter MeasureTheory Set
open scoped Topology InnerProduct InnerProductSpace ENNReal

def cut_E2_mixture : Prop :=
  ∀ D : CutTrial, CutMixture D.α D.T D.g D.flow.Φ D.F →
    (∀ N, D.a N = velocityScore (D.F N)) → cut_tri_restriction_input D

def cut_coulomb : Prop :=
  ∀ {T : ℝ} {f : ℝ → Phase → ℝ}
    (_hf : StrongProfile 2 T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow 2 (S N)),
    ∃ P : (N : ℕ) → ConfigObservable N,
      (∀ N, Measurable (Function.uncurry (P N))) ∧
      (∀ N, TransportDifferentiable T (S N) (P N)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        ∀ Z : Config N, |P N s Z| ≤ C) ∧
      (∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P N) (bKernel (linearisedKernel 2 f)) s) ∧
      ∀ ε : ℝ, 0 < ε → LessSimENNReal
        (fun N : ℕ => microCoulombSupremum T f S P (bKernel (linearisedKernel 2 f)) N)
        (fun N : ℕ => (N : ℝ) ^ ε)

def cut_coulomb_pointwise : Prop :=
  ∀ {T : ℝ} {f : ℝ → Phase → ℝ}
    (_hf : StrongProfile 2 T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow 2 (S N)),
    ∃ P : (N : ℕ) → ConfigObservable N,
      (∀ N, Measurable (Function.uncurry (P N))) ∧
      (∀ N, TransportDifferentiable T (S N) (P N)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        ∀ Z : Config N, |P N s Z| ≤ C) ∧
      (∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P N) (bKernel (linearisedKernel 2 f)) s) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Icc 0 T, microCoulombError T f (S N) (P N)
          (bKernel (linearisedKernel 2 f)) s ≤ C * (N : ℝ)^ε

def cut_symbol : Prop :=
  ∀ {T : ℝ} {f : ℝ → Phase → ℝ}
    (_hbase : BaseProfile 2 T f) (_hpoly : UniformPolynomialLogDerivativeBounds T f)
    (a : ℝ → Phase → Pos) (_ha : UniformPolynomialSymbolBounds T a)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow 2 (S N)),
    ∃ P : (N : ℕ) → SymbolCorrectionFamily N,
      (∀ N, Measurable (Function.uncurry (P N f a))) ∧
      (∀ N, TransportDifferentiable T (S N) (P N f a)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        ∀ Z : Config N, |P N f a s Z| ≤ C) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        Integrable (Function.uncurry (symbolKernel 2 a s))
          ((vlasovMeasure f s).prod (vlasovMeasure f s)) ∧
        IsSeparatelyCentred (vlasovMeasure f s)
          (separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s))) ∧
      (∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P N f a)
          (fun r => separatelyCentredKernel (vlasovMeasure f r) (symbolKernel 2 a r)) s) ∧
      (∀ ε : ℝ, 0 < ε → LessSimENNReal
        (fun N : ℕ => microCoulombSupremum T f S (fun N => P N f a)
          (fun r => separatelyCentredKernel (vlasovMeasure f r) (symbolKernel 2 a r)) N)
        (fun N : ℕ => (N : ℝ) ^ ε)) ∧
      (∀ (N : ℕ) (f' : ℝ → Phase → ℝ) (a' : ℝ → Phase → Pos) s,
        s ∈ Set.Icc (0 : ℝ) T →
        (∀ t ∈ Set.Icc (0 : ℝ) (s + (N : ℝ) ^ (-2 * coulombOmega)), f t = f' t) →
        (∀ t ∈ Set.Icc (0 : ℝ) (s + (N : ℝ) ^ (-2 * coulombOmega)), a t = a' t) →
        ∀ r ∈ Set.Icc (0 : ℝ) s,
          P N f a r = P N f' a' r ∧
          ∀ Z : Config N, IsCollisionFree Z →
            particleTransportDerivative T (S N) (P N f a) r Z +
              pairKernelAverage
                (separatelyCentredKernel (vlasovMeasure f r) (symbolKernel 2 a r)) Z =
            particleTransportDerivative T (S N) (P N f' a') r Z +
              pairKernelAverage
                (separatelyCentredKernel (vlasovMeasure f' r) (symbolKernel 2 a' r)) Z)

def cut_symbol_pointwise : Prop :=
  ∀ {T : ℝ} {f : ℝ → Phase → ℝ}
    (_hbase : BaseProfile 2 T f) (_hpoly : UniformPolynomialLogDerivativeBounds T f)
    (a : ℝ → Phase → Pos) (_ha : UniformPolynomialSymbolBounds T a)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow 2 (S N)),
    ∃ P : (N : ℕ) → SymbolCorrectionFamily N,
      (∀ N, Measurable (Function.uncurry (P N f a))) ∧
      (∀ N, TransportDifferentiable T (S N) (P N f a)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        ∀ Z : Config N, |P N f a s Z| ≤ C) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        Integrable (Function.uncurry (symbolKernel 2 a s))
          ((vlasovMeasure f s).prod (vlasovMeasure f s)) ∧
        IsSeparatelyCentred (vlasovMeasure f s)
          (separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s))) ∧
      (∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P N f a)
          (fun r => separatelyCentredKernel (vlasovMeasure f r) (symbolKernel 2 a r)) s) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Icc 0 T, microCoulombError T f (S N) (P N f a)
          (fun r => separatelyCentredKernel (vlasovMeasure f r) (symbolKernel 2 a r)) s ≤ C * (N : ℝ)^ε) ∧
      (∀ (N : ℕ) (f' : ℝ → Phase → ℝ) (a' : ℝ → Phase → Pos) s,
        s ∈ Set.Icc (0 : ℝ) T →
        (∀ t ∈ Set.Icc (0 : ℝ) (s + (N : ℝ) ^ (-2 * coulombOmega)), f t = f' t) →
        (∀ t ∈ Set.Icc (0 : ℝ) (s + (N : ℝ) ^ (-2 * coulombOmega)), a t = a' t) →
        ∀ r ∈ Set.Icc (0 : ℝ) s,
          P N f a r = P N f' a' r ∧
          ∀ Z : Config N, IsCollisionFree Z →
            particleTransportDerivative T (S N) (P N f a) r Z +
              pairKernelAverage
                (separatelyCentredKernel (vlasovMeasure f r) (symbolKernel 2 a r)) Z =
            particleTransportDerivative T (S N) (P N f' a') r Z +
              pairKernelAverage
                (separatelyCentredKernel (vlasovMeasure f' r) (symbolKernel 2 a' r)) Z)

def cut_upper : Prop :=
  ∀ {α T : ℝ} {f : ℝ → Phase → ℝ}
    (_hα1 : 1 < α) (_hαmax : α ≤ maxSubcriticalAlpha)
    (_hbase : BaseProfile α T f)
    (_hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (χ : ℝ → ℝ) (_hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow α (S N)) (_hge : shortProofThreshold ≤ α),
    ∃ P : (N : ℕ) → ℝ → ConfigObservable N,
      (∀ N R, 0 < R → SmoothSymmetricCorrection T (S N) (P N R)) ∧
      (∀ N R s, 0 < R → s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P N R)
          (fun r z z' => bKernel (linearisedKernel α f) r z z' -
            bKernel (regularisedLinearisedKernel α χ R f) r z z') s) ∧
      Tendsto (fun R : ℝ => limsup
        (fun N : ℕ => microSubcriticalSupremum α T f χ S P N R) atTop)
        (𝓝[>] 0) (𝓝 0)


/-- Both regularized-family conclusions. No symbol-midpoint or general
symbol assembly hypothesis is needed for these two score conclusions. -/
theorem cut_micro_mixture
    (hsign : cut_sign_input) (htrans : cut_transcost_input)
    (hsigned : ∀ D, ¬ cut_is_score D → cut_signed_at D)
    (htransport : ∀ D, ¬ cut_is_score D → cut_transport_at D)
    (h0m : cut_forest_mixture cut_moving_regular_at) (h0t : cut_moving_transport_integrable)
    (hgood : cut_forest_mixture cut_mix_good_at)
    (hscore : cut_forest_mixture cut_path_score_at)
    (h6b : cut_transport_rows → cut_E0 → cut_E3 → cut_E4 → cut_E5 → cut_E6a → cut_E6b)
    (h8b : cut_discard_mixture)
    (h8c : cut_E0 → cut_E8a → cut_E8b → cut_E8c_mixture)
    (h8d : cut_E0 → cut_E8a → cut_E8b → cut_E8d)
    : (∀ {T : ℝ} {F : ℕ → ℝ → Phase → ℝ}, cut_score_family 2 T F → cut_zov T F) ∧
      cut_upper_family := by
  have signed : cut_signed_rows := fun D => Classical.byCases
    (cut_signed_score hsign D) (hsigned D)
  have transport : cut_transport_rows := fun D => Classical.byCases
    (cut_transport_score htrans D) (htransport D)
  have hgood := cut_mix_good_cases hgood
  obtain ⟨h1,h5d,h5r,_⟩ := cut_path_consequences hgood hscore
  have h2 : cut_E2 := by
    apply cut_tri_E2_of_mixture_conditional
    intro D hm ha
    obtain ⟨_,hl,_,hA,hT⟩ := cut_path_inputs D hm (hgood D) (hscore D hm ha)
    exact cut_path_tri_polynomial_E2 D hm hl hA hT
  have h1 := cut_repeat_cases.mpr h1
  have h4 : cut_visit_tree := by
    apply cut_visit_cases
    intro D hm ha
    obtain ⟨he,hl,_,hA,hT⟩ := cut_path_inputs D hm (hgood D) (hscore D hm ha)
    exact cut_path_E4 D he hl hA hT
  have h6a := cut_tree_cases.mpr (cut_path_pair_tree_mixture hgood hscore)
  have h5d := cut_forest_distinct_cases h5d
  have h5r : cut_triple_repeated_forest := cut_forest_cases cut_tree_repeated_ordinary h5r
  have triple := cut_E5_of_forest signed h1 h2 h5d h5r
  have hsource := cut_path_source hscore
  have h7 := cut_path_E7 signed h0m hgood hscore
  have h0 := cut_moving_E0 h0m h0t h7 hsource
  have h3 : cut_forest_mixture cut_swc_at := by
    apply cut_swc_mixture_of_bounds hgood
    intro D hm ha ε hε
    obtain ⟨L,hL,H⟩ := hscore D hm ha hε
    exact ⟨L,hL,H.mono fun N hN t ht => (hN t ht).1⟩
  have raw := h6b transport h0 (cut_swc_cases h3) (cut_visit_assembly h4 h2) triple
    (cut_pair_assembly signed h1 h6a)
  have h8b := cut_discard_mixture_cases.mpr h8b
  have clipped := cut_clip_assembly h0 raw h7 hsource
  exact cut_score_limits (cut_E8c_of_mixture (h8c h0 clipped h8b) clipped h8b) (h8d h0 clipped h8b)

/-- The arrows specify the available earlier estimates. E8c, E8d and E9
are separated into their shell estimates. The symbol assembly uses the
symbol midpoint, the clipped primitive and the discard estimate. -/
theorem cut_micro_of_sign
    (hsign : cut_sign_input) (htrans : cut_transcost_input)
    (hsigned : ∀ D, ¬ cut_is_score D → cut_signed_at D)
    (htransport : ∀ D, ¬ cut_is_score D → cut_transport_at D)
    (hmid : cut_symbol_mid_truncated)
    (h0m : cut_forest_mixture cut_moving_regular_at) (h0t : cut_moving_transport_integrable)
    (hgood : cut_forest_mixture cut_mix_good_at)
    (hscore : cut_forest_mixture cut_path_score_at)
    (h6b : cut_transport_rows → cut_E0 → cut_E3 → cut_E4 → cut_E5 → cut_E6a → cut_E6b)
    (h8b : cut_discard_mixture)
    (h8c : cut_E0 → cut_E8a → cut_E8b → cut_E8c_mixture)
    (h8d : cut_E0 → cut_E8a → cut_E8b → cut_E8d) :
    cut_coulomb ∧ cut_symbol ∧ cut_upper := by
  have signed : cut_signed_rows := fun D => Classical.byCases
    (cut_signed_score hsign D) (hsigned D)
  have transport : cut_transport_rows := fun D => Classical.byCases
    (cut_transport_score htrans D) (htransport D)
  have hgood := cut_mix_good_cases hgood
  obtain ⟨h1,h5d,h5r,_⟩ := cut_path_consequences hgood hscore
  have h2 : cut_E2 := by
    apply cut_tri_E2_of_mixture_conditional
    intro D hm ha
    obtain ⟨_,hl,_,hA,hT⟩ := cut_path_inputs D hm (hgood D) (hscore D hm ha)
    exact cut_path_tri_polynomial_E2 D hm hl hA hT
  have h1 := cut_repeat_cases.mpr h1
  have h4 : cut_visit_tree := by
    apply cut_visit_cases
    intro D hm ha
    obtain ⟨he,hl,_,hA,hT⟩ := cut_path_inputs D hm (hgood D) (hscore D hm ha)
    exact cut_path_E4 D he hl hA hT
  have h6a := cut_tree_cases.mpr (cut_path_pair_tree_mixture hgood hscore)
  have h5d := cut_forest_distinct_cases h5d
  have h5r : cut_triple_repeated_forest := cut_forest_cases cut_tree_repeated_ordinary h5r
  have triple := cut_E5_of_forest signed h1 h2 h5d h5r
  have hsource := cut_path_source hscore
  have h7 := cut_path_E7 signed h0m hgood hscore
  have h0 := cut_moving_E0 h0m h0t h7 hsource
  have h3 : cut_forest_mixture cut_swc_at := by
    apply cut_swc_mixture_of_bounds hgood
    intro D hm ha ε hε
    obtain ⟨L,hL,H⟩ := hscore D hm ha hε
    exact ⟨L,hL,H.mono fun N hN t ht => (hN t ht).1⟩
  have raw := h6b transport h0 (cut_swc_cases h3) (cut_visit_assembly h4 h2) triple
    (cut_pair_assembly signed h1 h6a)
  have h8b := cut_discard_mixture_cases.mpr h8b
  have clipped := cut_clip_assembly h0 raw h7 hsource
  obtain ⟨hc,hd⟩ := cut_score_limits (cut_E8c_of_mixture (h8c h0 clipped h8b) clipped h8b) (h8d h0 clipped h8b)
  refine ⟨?_, ?_, ?_⟩
  · intro T f hf S hS
    exact hc (F := fun _ => f) (Or.inl ⟨f,hf,fun _ => rfl⟩) S hS
  · intro T f hf hp a ha S hS
    obtain ⟨P,hm,ht,hb,hq,hi,he,hl⟩ := cut_symbol_end (cut_symbol_mid_of_truncated hmid) clipped h8b hf hp a ha S hS
    refine ⟨P,hm,ht,hb,hq,hi,fun ε hε => ?_,hl⟩
    obtain ⟨C,hC,H⟩ := he ε hε
    refine ⟨C,hC,H.mono fun N hN => sSup_le ?_⟩
    rintro _ ⟨t,rfl⟩
    exact ENNReal.ofReal_le_ofReal (hN t t.property)
  · intro α T f hα hmax _ hf χ hχ S hS hge
    exact hd (F := fun _ => f) hα hmax (Or.inl ⟨f,hf hge,fun _ => rfl⟩) χ hχ S hS

end RieszChaos.ProofsB
