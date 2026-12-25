module

public import ChaosF.Final.Proofs.CltTop
public import ChaosF.Final.Proofs.AdjExist

/-! # CLT: the final form `clt_of_weak` (prefix `clt_`)

`clt_of_weak` is `main_clt` (`CltConclusion` of `Further.lean`, here `clt_Conclusion`) with the following hypotheses only:
* `hW0`: the statement of `main_weak` (`Extras.lean`), copied verbatim in the copies `adj_WeakTest` and `clt_WeakGood` of
  `AdjDefs` and `CltTop`, quantified over the padded window, the bound `K` and the datum constants (`main_weak` at `pad'` is used
  for the adjoint tests on the window `pad' ≤ pad`);
* `hf`: `ChaosData T pad C₀ c₀ f`; `hf'`: the copy `adj_ExtraRegularity` of `ExtraRegularity`;
* `h2`: the operator statement `adj_J2Stmt` (from `adj_op`, not yet proved; taken as a hypothesis);
* the adjoint existence and uniqueness is the theorem `adj_exists_unique`, applied with `adj_Data` (built from `hf`, `hf'`) and the
  reference flow of `tag_refFlow_exists`.

Monotonicity in the padding: `ChaosData T pad C c f → ChaosData T pad' C c f` for `0 < pad' ≤ pad` (all fields are statements on
`paddedWindow T pad'`, which is contained in `paddedWindow T pad`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-- `ChaosData` restricts to a smaller padding (every field is a statement on the padded window, which only shrinks). -/
theorem clt_chaos_mono {T pad pad' C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hp' : 0 < pad')
    (hle : pad' ≤ pad) : ChaosData T pad' C c f where
  T_pos := hf.T_pos
  pad_pos := hp'
  C_pos := hf.C_pos
  c_pos := hf.c_pos
  smooth := hf.smooth.mono (Set.prod_mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) subset_rfl)
  positive := fun t ht => hf.positive t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  probability := fun t ht => hf.probability t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  equation := fun t ht => hf.equation t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  density_derivatives := fun t ht => hf.density_derivatives t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  field_score_derivatives := fun t ht => hf.field_score_derivatives t ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- **`main_clt` (`clt_of_weak`)**, from `main_weak` (as the hypothesis `hW0`), `ChaosData`, the extra regularity and `adj_J2Stmt`. -/
theorem clt_of_weak (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad : ℝ) (f : ℝ → Phase → ℝ)
    (hW0 : ∀ T pad C₀ c₀ K : ℝ, 0 < T → 0 < pad → 0 < C₀ → 0 < c₀ → 0 < K →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
        ∀ φ : ℝ → Phase → ℝ, adj_WeakTest T pad K φ → ∀ N : ℕ, 2 ≤ N →
          (productLaw f 0 N) {Z₀ : Config N | ¬ clt_WeakGood ζ β T C f φ Z₀} ≤
            ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)))
    (C₀ c₀ : ℝ) (hf : ChaosData T pad C₀ c₀ f) (hf' : adj_ExtraRegularity T pad f)
    (h2 : adj_J2Stmt T pad f) :
    clt_Conclusion ζ β T pad f := by
  have hT : 0 < T := hf.T_pos
  have hpad : 0 < pad := hf.pad_pos
  have h0mem : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos, hf.T_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  have h0 := fin_dens_chaos hf h0mem
  -- the adjoint existence and uniqueness (`adj_exists_unique`)
  have hD : adj_Data T pad f :=
    { smooth := hf.smooth, positive := hf.positive, probability := hf.probability, equation := hf.equation, extra := hf' }
  obtain ⟨Φ, hΦ⟩ := tag_refFlow_exists hf
  have hAdj := adj_exists_unique hT hpad hD hΦ h2
  -- `main_weak` on the windows `pad' ≤ pad` (monotonicity of the data)
  have hWeak : ∀ K : ℝ, 0 < K → ∀ pad' ∈ Ioc 0 pad, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ φ : ℝ → Phase → ℝ,
      adj_WeakTest T pad' K φ → ∀ N : ℕ, 2 ≤ N →
        (productLaw f 0 N) {Z₀ : Config N | ¬ clt_WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
    intro K hK pad' hp'
    obtain ⟨C, c, hC, hc, h⟩ := hW0 T pad' C₀ c₀ K hT hp'.1 hf.C_pos hf.c_pos hK
    exact ⟨C, c, hC, hc, fun φ hφ N hN => h f (clt_chaos_mono hf hp'.1 hp'.2) φ hφ N hN⟩
  exact clt_of ζ hζ β T pad f hT h0.meas (fun z => (h0.pos z).le) h0.int h0.one hWeak hAdj

end ChaosF.Proofs
