module

public import ChaosF.Final.ExtrasDefs
public import ChaosF.Final.Proofs.SgfB
public import ChaosF.Final.Proofs.SgfPh5

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff

/-- Input of Part B: the conclusion `MainConclusion` (as in `flx_Main` of `FluxDefs.lean`). -/
def sgf_Main (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ (N : ℕ), 2 ≤ N → MainConclusion ζ β T C c f N

/-- Input of Part B (one-particle entropy, the consequence of `flx_marg_kl`). -/
def sgf_MargKL (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ (N : ℕ) (hN : 2 ≤ N), ∀ t ∈ Icc 0 T,
      klDiv (firstMarginal (N := N) ζ β f t (by omega))
        (volume.withDensity (fun z => ENNReal.ofReal (f t z))) ≤
        ENNReal.ofReal (C * likelihoodScale N / N)

/-- Input of Part B (sup bound of the density, clause 2 of `flx_F6Stmt`). -/
def sgf_Sup (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ (N : ℕ) (hN : 2 ≤ N), ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume : Measure Pos),
      ((firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst).rnDeriv volume x ≤
        ENNReal.ofReal (C * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N))

/-- General form of `sgf_Main` for a class `Cls` of densities. -/
def sgf_MainG (ζ : ℝ → ℝ) (β T : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
    ∀ (N : ℕ), 2 ≤ N → MainConclusion ζ β T C c f N

/-- General form of `sgf_MargKL` for a class `Cls` of densities. -/
def sgf_MargKLG (ζ : ℝ → ℝ) (β T : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
    ∀ (N : ℕ) (hN : 2 ≤ N), ∀ t ∈ Icc 0 T,
      klDiv (firstMarginal (N := N) ζ β f t (by omega))
        (volume.withDensity (fun z => ENNReal.ofReal (f t z))) ≤
        ENNReal.ofReal (C * likelihoodScale N / N)

/-- General form of `sgf_Sup` for a class `Cls` of densities. -/
def sgf_SupG (ζ : ℝ → ℝ) (β T : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
    ∀ (N : ℕ) (hN : 2 ≤ N), ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume : Measure Pos),
      ((firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst).rnDeriv volume x ≤
        ENNReal.ofReal (C * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N))

theorem sgf_MainG_iff (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) :
    sgf_Main ζ β T pad C₀ c₀ ↔ sgf_MainG ζ β T (ChaosData T pad C₀ c₀) := Iff.rfl

theorem sgf_MargKLG_iff (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) :
    sgf_MargKL ζ β T pad C₀ c₀ ↔ sgf_MargKLG ζ β T (ChaosData T pad C₀ c₀) := Iff.rfl

theorem sgf_SupG_iff (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) :
    sgf_Sup ζ β T pad C₀ c₀ ↔ sgf_SupG ζ β T (ChaosData T pad C₀ c₀) := Iff.rfl

/-- Part B: the quadratic term of the flux (`main_signed_flux`, TeX L11656-11667). -/
theorem sgf_quadG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β T pad C₀ c₀ : ℝ)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hM : sgf_MainG ζ β T Cls) (hMarg : sgf_MargKLG ζ β T Cls)
    (hSup : sgf_SupG ζ β T Cls) (hForm : sgp_FormStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
      ∀ (N : ℕ) (hN : 2 ≤ N), ∀ u ∈ Icc 0 T, ∀ (A : Phase → Pos) (K : ℝ),
        Measurable A → 0 ≤ K → (∀ z, ‖A z‖ ≤ K) →
        Integrable (fun z : Phase => inner ℝ (A z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1))
          (firstMarginal (N := N) ζ β f u (by omega)) ∧
        Integrable (fun z : Phase => inner ℝ (A z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1) * f u z) volume ∧
        |∫ z, inner ℝ (A z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1)
            ∂(firstMarginal (N := N) ζ β f u (by omega)) -
          ∫ z, inner ℝ (A z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1) * f u z|
          ≤ C * K * likelihoodScale N ^ 2 / N := by
  obtain ⟨Cφ, hCφ, hφ⟩ := sgf_phase hForm
  obtain ⟨Cm, hCm, hMg⟩ := hMarg
  obtain ⟨Cs, hCs, hSu⟩ := hSup
  obtain ⟨_C, _c, _hC, _hc, hMain⟩ := hM
  have hRnn : 0 ≤ |C₀| * ∫ v : Pos, Real.exp (-c₀ * ‖v‖) :=
    mul_nonneg (abs_nonneg _) (integral_nonneg fun v => (Real.exp_pos _).le)
  obtain ⟨K1, hK1, hArith⟩ := sgp_arith2 hCm hCs hRnn
  refine ⟨Cφ * K1, mul_pos hCφ hK1, ?_⟩
  intro f hfC N hN u hu A K hAm hK0 hAK
  have hd := hCls f hfC
  have hN0 : 0 < N := by omega
  have hpad : u ∈ paddedWindow T pad := by
    unfold paddedWindow
    exact Set.mem_Ioo.2 ⟨by linarith [hu.1, hd.pad_pos], by linarith [hu.2, hd.pad_pos]⟩
  have hprob : IsProbabilityMeasure (particleLaw (N := N) ζ β f u) := ((hMain f hfC N hN).1).2.1 u
  haveI : IsFiniteMeasure (firstMarginal (N := N) ζ β f u hN0) := by
    unfold firstMarginal
    infer_instance
  have hdel : ∀ x : Pos, fluxField (N := N) ζ β f u hN0 x - E f u x =
      sgpDelta (firstMarginal (N := N) ζ β f u hN0) (f u) x := fun x => rfl
  have hfm : Measurable (fun z : Phase => f u z) := (sgp_slice_cont hd hpad).measurable
  have hfpos : ∀ z : Phase, 0 < f u z := fun z => hd.positive u hpad z
  have hfi : Integrable (f u) volume := (hd.probability u hpad).1
  have hint : (∫ z, f u z) = 1 := (hd.probability u hpad).2
  have hslice_bd : ∀ x : Pos, (∫ v, f u (x, v)) ≤ |C₀| * ∫ v : Pos, Real.exp (-c₀ * ‖v‖) :=
    fun x => (sgp_slice_mass hd hpad x).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (integral_nonneg fun v => (Real.exp_pos _).le))
  have hLpos : 0 < likelihoodScale N := by
    unfold likelihoodScale
    exact Real.rpow_pos_of_pos (Nat.cast_pos.2 hN0) _
  have hL1 : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by unfold eta; norm_num)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hD0 : 0 < Cm * likelihoodScale N / N :=
    div_pos (mul_pos hCm hLpos) (by linarith)
  have hMpos : (1 : ℝ) ≤ max 1 (Cs * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N)) :=
    le_max_left _ _
  have hKL := hMg f hfC N hN u hu
  have hsup : ∀ᵐ x ∂(volume : Measure Pos),
      ((firstMarginal (N := N) ζ β f u hN0).map Prod.fst).rnDeriv volume x ≤
        ENNReal.ofReal (max 1 (Cs * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N))) :=
    (hSu f hfC N hN u hu).mono fun x hx => hx.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  obtain ⟨h1, h2, h3⟩ := hφ (firstMarginal (N := N) ζ β f u hN0) (f u)
    (|C₀| * ∫ v : Pos, Real.exp (-c₀ * ‖v‖))
    (max 1 (Cs * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N)))
    (Cm * likelihoodScale N / N) hfm hfpos hfi hint (fun x => sgp_slice_int hd hpad x) hslice_bd hRnn
    hMpos hD0 hKL hsup A K hAm hK0 hAK
  have hbound := hArith (likelihoodScale N) (N : ℝ) hL1 hN2
  simp only [hdel]
  refine ⟨h1, h2, le_trans h3 ?_⟩
  have hX := mul_le_mul_of_nonneg_left hbound (mul_nonneg hCφ.le hK0)
  calc _ ≤ Cφ * K * (K1 * (likelihoodScale N ^ 2 / N)) := hX
    _ = Cφ * K1 * K * likelihoodScale N ^ 2 / N := by ring

/-- The quadratic term of the flux for `ChaosData` (corollary of `sgf_quadG`). -/
theorem sgf_quad (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β T pad C₀ c₀ : ℝ)
    (hM : sgf_Main ζ β T pad C₀ c₀) (hMarg : sgf_MargKL ζ β T pad C₀ c₀)
    (hSup : sgf_Sup ζ β T pad C₀ c₀) (hForm : sgp_FormStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ (N : ℕ) (hN : 2 ≤ N), ∀ u ∈ Icc 0 T, ∀ (A : Phase → Pos) (K : ℝ),
        Measurable A → 0 ≤ K → (∀ z, ‖A z‖ ≤ K) →
        Integrable (fun z : Phase => inner ℝ (A z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1))
          (firstMarginal (N := N) ζ β f u (by omega)) ∧
        Integrable (fun z : Phase => inner ℝ (A z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1) * f u z) volume ∧
        |∫ z, inner ℝ (A z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1)
            ∂(firstMarginal (N := N) ζ β f u (by omega)) -
          ∫ z, inner ℝ (A z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1) * f u z|
          ≤ C * K * likelihoodScale N ^ 2 / N :=
  sgf_quadG ζ hζ β T pad C₀ c₀ (ChaosData T pad C₀ c₀) (fun _ h => h.toBaseData)
    ((sgf_MainG_iff ζ β T pad C₀ c₀).1 hM) ((sgf_MargKLG_iff ζ β T pad C₀ c₀).1 hMarg)
    ((sgf_SupG_iff ζ β T pad C₀ c₀).1 hSup) hForm

end ChaosF.Proofs