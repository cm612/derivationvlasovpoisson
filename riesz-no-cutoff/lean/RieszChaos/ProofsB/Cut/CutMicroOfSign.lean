module
public import RieszChaos.ProofsB.Cut.OuterMixStage
public import RieszChaos.ProofsB.Cut.OuterAnnulusMixTriple
public import RieszChaos.ProofsB.Cut.OuterAnnulusClose
public import RieszChaos.ProofsB.Cut.AsmRefRows
public import RieszChaos.ProofsB.Cut.SubUpperCanonical
public import RieszChaos.ProofsB.Cut.CoulMixtureClose
public import RieszChaos.ProofsB.Cut.DiscardMixtureClose
public import RieszChaos.ProofsB.Cut.MicroCanonical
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


theorem cut_outer_mixture_all :
    cut_forest_mixture (fun D => D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_sub_independent_input D) :=
  fun D hm ha _ hα => cut_outer_mix_stage D hm ha hα (cut_outer_mix_triple_all D hm ha hα)

/-- Both regularized-family conclusions. No symbol-midpoint or general
symbol assembly hypothesis is needed for these two score conclusions. -/
theorem cut_micro_mixture
    (hsign : cut_sign_input) (htrans : cut_transcost_input)
    (hsigned : ∀ D, ¬ cut_is_score D → cut_signed_at D)
    (htransport : ∀ D, ¬ cut_is_score D → cut_transport_at D)
    (hgood : cut_forest_mixture cut_mix_good_at)
    (h8c : cut_coul_mixture_midpoint)
    (hmiddle : cut_forest_mixture (fun D => D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_sub_midpoint_shells D))
    : (∀ {T : ℝ} {F : ℕ → ℝ → Phase → ℝ}, cut_score_family 2 T F → cut_zov T F) ∧
      cut_upper_family := by
  have signed : cut_signed_rows := fun D => Classical.byCases
    (cut_signed_score hsign D) (hsigned D)
  have transport : cut_transport_rows := fun D => Classical.byCases
    (cut_transport_score htrans D) (htransport D)
  obtain ⟨h0,clipped⟩ := cut_micro_canonical hgood
    (cut_asm_ref_all cut_path_flow_all cut_path_symbol_all
      (fun D hm ha _ he => cut_mix_score_phase_growth D hm ha he)) signed transport
  have h8b := cut_E8b_proof
  exact cut_score_limits (cut_E8c_of_mixture (cut_E8c_mixture_of_midpoint h8c clipped h8b) clipped h8b)
    (cut_E8d_assembly h0 clipped h8b hmiddle cut_outer_mixture_all
      (fun D hd _ hα => cut_outer_last_score D hd hα))

/-- The arrows specify the available earlier estimates. E8c, E8d and E9
are separated into their shell estimates. The symbol assembly uses the
symbol midpoint, the clipped primitive and the discard estimate. -/
theorem cut_micro_of_sign
    (hsign : cut_sign_input) (htrans : cut_transcost_input)
    (hsigned : ∀ D, ¬ cut_is_score D → cut_signed_at D)
    (htransport : ∀ D, ¬ cut_is_score D → cut_transport_at D)
    (hmid : cut_symbol_mid_truncated)
    (hgood : cut_forest_mixture cut_mix_good_at)
    (h8c : cut_coul_mixture_midpoint)
    (hmiddle : cut_forest_mixture (fun D => D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_sub_midpoint_shells D)) :
    cut_coulomb ∧ cut_symbol ∧ cut_upper := by
  have signed : cut_signed_rows := fun D => Classical.byCases
    (cut_signed_score hsign D) (hsigned D)
  have transport : cut_transport_rows := fun D => Classical.byCases
    (cut_transport_score htrans D) (htransport D)
  obtain ⟨h0,clipped⟩ := cut_micro_canonical hgood
    (cut_asm_ref_all cut_path_flow_all cut_path_symbol_all
      (fun D hm ha _ he => cut_mix_score_phase_growth D hm ha he)) signed transport
  have h8b := cut_E8b_proof
  obtain ⟨hc,hd⟩ := cut_score_limits (cut_E8c_of_mixture (cut_E8c_mixture_of_midpoint h8c clipped h8b) clipped h8b)
    (cut_E8d_assembly h0 clipped h8b hmiddle cut_outer_mixture_all
      (fun D hd _ hα => cut_outer_last_score D hd hα))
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
