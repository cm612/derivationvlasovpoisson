module

public import RieszChaos.ProofsB.Cut.ScoreFamily

@[expose] public section
namespace RieszChaos.ProofsB
open Filter MeasureTheory Set
open scoped Topology InnerProduct InnerProductSpace ENNReal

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


/-- Signed disjoint blocks evaluated on the actual symbol, including the
regularized family. Unit multiplier normalization suffices by multilinearity. -/
noncomputable def cut_block_value (D : CutTrial) (n : ℕ) {N : ℕ}
    (b : SignBlock N) (s u : ℝ) (Z : Config N) : ℝ :=
  match b with
  | .pair i j _ => cut_raw D n N s i j u Z
  | .triple i j k _ _ _ Θ => Θ (Z i) (Z k) * cut_raw D n N s i j u Z

def cut_signed_rows : Prop :=
  ∀ D : CutTrial, ∀ r : ℕ, r ≤ 64 →
  cut_uniform D (fun N => (signRstar D.row N ^ (2 + (D.row.d : ℝ)) / signH D.row N) ^ r)
    fun n N s B => ∀ blocks : Fin r → SignBlock N,
      SignBlocksDisjoint blocks → (∀ e, (blocks e).valid) →
      (∀ e, ∀ z w, |(blocks e).multiplier z w| ≤
        if (blocks e).isTriple then switchS D.row N z w else 1) →
      ∀ u : Fin r → ℝ, (∀ e, u e ∈ Icc 0 (signH D.row N)) →
      let X := fun Z => ∏ e, cut_block_value D n (blocks e) s (u e) Z
      Integrable X (productLaw (D.F N) s N) ∧
        |∫ Z, X Z ∂productLaw (D.F N) s N| ≤ B * signM D.row N ^ signTripleCount blocks

def cut_transport_rows : Prop := ∀ D : CutTrial,
  cut_uniform D (S11.transcostBound D.row) fun n N s B =>
    cut_transcost D.flow (D.F N) (D.a N) D.χ D.row n N s ≤ B

/-- Both regularized-family conclusions. No symbol-midpoint or general
symbol assembly hypothesis is needed for these two score conclusions. -/
theorem cut_micro_mixture
    (hsign : cut_sign_input) (htrans : cut_transcost_input)
    (hsigned : cut_sign_input → cut_signed_rows)
    (htransport : cut_transcost_input → cut_transport_rows)
    (h0 : cut_E0) (h1 : cut_E1) (h2 : cut_E2)
    (h3 : cut_transcost_input → cut_E3)
    (h4 : cut_E2 → cut_E4)
    (h5 : cut_signed_rows → cut_E1 → cut_E2 → cut_E5)
    (h6a : cut_signed_rows → cut_E1 → cut_E6a)
    (h6b : cut_transport_rows → cut_E0 → cut_E3 → cut_E4 → cut_E5 → cut_E6a → cut_E6b)
    (h7 : cut_signed_rows → cut_E1 → cut_E2 → cut_E7)
    (hsource : cut_E8source)
    (h8b : cut_E8b)
    (h8c : cut_E0 → cut_E8a → cut_E8b → cut_E8c)
    (h8d : cut_E0 → cut_E8a → cut_E8b → cut_E8d)
    : (∀ {T : ℝ} {F : ℕ → ℝ → Phase → ℝ}, cut_score_family 2 T F → cut_zov T F) ∧
      cut_upper_family := by
  have signed := hsigned hsign
  have raw := h6b (htransport htrans) h0 (h3 htrans) (h4 h2) (h5 signed h1 h2) (h6a signed h1)
  have clipped := cut_clip_assembly h0 raw (h7 signed h1 h2) hsource
  exact cut_score_limits (h8c h0 clipped h8b) (h8d h0 clipped h8b)

/-- The arrows specify the available earlier estimates. E8c, E8d and E9
are the remaining shell assemblies, not consequences of the score estimate
alone. Symbol and mixture transfers are explicit obligations. -/
theorem cut_micro_of_sign
    (hsign : cut_sign_input) (htrans : cut_transcost_input)
    (hsigned : cut_sign_input → cut_signed_rows)
    (htransport : cut_transcost_input → cut_transport_rows)
    (hmid : cut_symbol_mid)
    (h0 : cut_E0) (h1 : cut_E1) (h2 : cut_E2)
    (h3 : cut_transcost_input → cut_E3)
    (h4 : cut_E2 → cut_E4)
    (h5 : cut_signed_rows → cut_E1 → cut_E2 → cut_E5)
    (h6a : cut_signed_rows → cut_E1 → cut_E6a)
    (h6b : cut_transport_rows → cut_E0 → cut_E3 → cut_E4 → cut_E5 → cut_E6a → cut_E6b)
    (h7 : cut_signed_rows → cut_E1 → cut_E2 → cut_E7)
    (hsource : cut_E8source)
    (h8b : cut_E8b)
    (h8c : cut_E0 → cut_E8a → cut_E8b → cut_E8c)
    (h8d : cut_E0 → cut_E8a → cut_E8b → cut_E8d)
    (h9 : cut_symbol_mid → cut_E0 → cut_E8a → cut_E8b → cut_symbol_pointwise) :
    cut_coulomb ∧ cut_symbol ∧ cut_upper := by
  have signed := hsigned hsign
  have raw := h6b (htransport htrans) h0 (h3 htrans) (h4 h2) (h5 signed h1 h2) (h6a signed h1)
  have clipped := cut_clip_assembly h0 raw (h7 signed h1 h2) hsource
  obtain ⟨hc,hd⟩ := cut_score_limits (h8c h0 clipped h8b) (h8d h0 clipped h8b)
  refine ⟨?_, ?_, ?_⟩
  · intro T f hf S hS
    exact hc (F := fun _ => f) (Or.inl ⟨f,hf,fun _ => rfl⟩) S hS
  · intro T f hf hp a ha S hS
    obtain ⟨P,hm,ht,hb,hq,hi,he,hl⟩ := h9 hmid h0 clipped h8b hf hp a ha S hS
    refine ⟨P,hm,ht,hb,hq,hi,fun ε hε => ?_,hl⟩
    obtain ⟨C,hC,H⟩ := he ε hε
    refine ⟨C,hC,H.mono fun N hN => sSup_le ?_⟩
    rintro _ ⟨t,rfl⟩
    exact ENNReal.ofReal_le_ofReal (hN t t.property)
  · intro α T f hα hmax _ hf χ hχ S hS hge
    exact hd (F := fun _ => f) hα hmax (Or.inl ⟨f,hf hge,fun _ => rfl⟩) χ hχ S hS hge

end RieszChaos.ProofsB
