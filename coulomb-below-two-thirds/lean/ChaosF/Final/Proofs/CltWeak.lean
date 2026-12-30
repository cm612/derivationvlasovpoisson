module

public import ChaosF.Final.Proofs.CltTop
public import ChaosF.Final.Proofs.AdjExist
public import ChaosF.Gen.DensBasicB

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

/-- **`clt_of_weakG`**: the CLT for a family of classes `Cl p` of data on the window `p` (`Cl pad` is the class of the
statement, `Cl p ⊆ Cl p'` for `p' ≤ p` is `hmono`).  The weak bound `hW0` is the statement of `main_weak` for the class
`Cl p` at every window `p ∈ (0, pad]` and every bound `K`; the data are `BaseData` with the constants `C₁`, `c₁`.
The reference flow is `dns_referenceFlow_exists`.  -/
theorem clt_of_weakG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₁ c₁ : ℝ)
    (Cl : ℝ → (ℝ → Phase → ℝ) → Prop) (hCl : ∀ p f, Cl p f → BaseData T p C₁ c₁ f)
    (hmono : ∀ p' p f, 0 < p' → p' ≤ p → Cl p f → Cl p' f)
    (hW0 : ∀ p : ℝ, 0 < p → p ≤ pad → ∀ K : ℝ, 0 < K →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, Cl p f →
        ∀ φ : ℝ → Phase → ℝ, adj_WeakTest T p K φ → ∀ N : ℕ, 2 ≤ N →
          (productLaw f 0 N) {Z₀ : Config N | ¬ clt_WeakGood ζ β T C f φ Z₀} ≤
            ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)))
    (f : ℝ → Phase → ℝ) (hf : Cl pad f) (hf' : adj_ExtraRegularity T pad f)
    (h2 : adj_J2Stmt T pad f) :
    clt_Conclusion ζ β T pad f := by
  have hd := hCl pad f hf
  have hT : 0 < T := hd.T_pos
  have hpad : 0 < pad := hd.pad_pos
  have h0mem : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hd.pad_pos, hd.T_pos], by linarith [hd.pad_pos, hd.T_pos]⟩
  have h0 := fin_dens_chaos hd h0mem
  -- the reference flow (`dns_referenceFlow_exists`) and the adjoint existence and uniqueness (`adj_exists_unique`)
  obtain ⟨Φ, hΦ, -⟩ := ChaosF.dns_referenceFlow_exists hd
  have hD : adj_Data T pad f :=
    { smooth := hd.smooth, positive := hd.positive, probability := hd.probability, equation := hd.equation, extra := hf' }
  have hAdj := adj_exists_unique hT hpad hD hΦ h2
  -- the weak bound on the windows `pad' <= pad`
  have hWeak : ∀ K : ℝ, 0 < K → ∀ pad' ∈ Ioc 0 pad, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ φ : ℝ → Phase → ℝ,
      adj_WeakTest T pad' K φ → ∀ N : ℕ, 2 ≤ N →
        (productLaw f 0 N) {Z₀ : Config N | ¬ clt_WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
    intro K hK pad' hp'
    obtain ⟨C, c, hC, hc, h⟩ := hW0 pad' hp'.1 hp'.2 K hK
    exact ⟨C, c, hC, hc, fun φ hφ N hN => h f (hmono pad' pad f hp'.1 hp'.2 hf) φ hφ N hN⟩
  exact clt_of ζ hζ β T pad f hT h0.meas (fun z => (h0.pos z).le) h0.int h0.one hWeak hAdj

/-- **`main_clt` (`clt_of_weak`)**, from `main_weak` (as the hypothesis `hW0`), `ChaosData`, the extra regularity and `adj_J2Stmt`. -/
theorem clt_of_weak (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad : ℝ) (f : ℝ → Phase → ℝ)
    (hW0 : ∀ T pad C₀ c₀ K : ℝ, 0 < T → 0 < pad → 0 < C₀ → 0 < c₀ → 0 < K →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
        ∀ φ : ℝ → Phase → ℝ, adj_WeakTest T pad K φ → ∀ N : ℕ, 2 ≤ N →
          (productLaw f 0 N) {Z₀ : Config N | ¬ clt_WeakGood ζ β T C f φ Z₀} ≤
            ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)))
    (C₀ c₀ : ℝ) (hf : ChaosData T pad C₀ c₀ f) (hf' : adj_ExtraRegularity T pad f)
    (h2 : adj_J2Stmt T pad f) :
    clt_Conclusion ζ β T pad f :=
  clt_of_weakG ζ hζ β hβ T pad C₀ c₀ (fun p g => ChaosData T p C₀ c₀ g) (fun p g h => h.toBaseData)
    (fun p' p g hp' hle h => clt_chaos_mono h hp' hle)
    (fun p hp hle K hK => hW0 T p C₀ c₀ K hf.T_pos hp hf.C_pos hf.c_pos hK) f hf hf' h2

end ChaosF.Proofs
