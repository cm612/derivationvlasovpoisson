module

public import VPFPChaos.Endgame.Final

/-! # The shell claim of the companion note, stated for the original objects (`VPFP-occupation.tex`)

`occupation_shell_claim`: one good stopping time `ζ` of the product space (initial configuration, Wiener paths,
threshold), with the probability bound, the shell bound, the `r^{-4}` pair occupation bound and the expected number of
active labels, for all `N ≥ N₀` and all admissible initial densities. The statements are written on the original
product probability space; the transfer to the comparison space `Sp N` is by the measure preserving map `toSp`. -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Hierarchy VPFPChaos.Stops VPFPChaos.Girsanov
open scoped NNReal ENNReal

/-- The removal time `τ_i` of the label `i` on the product space (`CompSetting.tau` after `toSp`): `ζ ∧ inf{t : min_{j ≠ i} r_ij(t) ≤ b}`
with `b = N^{-2/3}` (paper L754). -/
noncomputable def ext_tau (I : Interaction) (N : ℕ) (ζ : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ → ℝ≥0∞)
    (i : Fin N) (ω : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ) : ℝ≥0∞ :=
  min (ζ ω) (⨅ (t : ℝ≥0) (_ : ∃ j, j ≠ i ∧
    rd I.geom (solAt I ω.1.2 ω.1.1 (min (t : ℝ≥0∞) (ζ ω)).toNNReal i).1
      (solAt I ω.1.2 ω.1.1 (min (t : ℝ≥0∞) (ζ ω)).toNNReal j).1 ≤ (N : ℝ) ^ (-(2 / 3 : ℝ))), (t : ℝ≥0∞))

open Classical in
/-- The number of active labels `m(t) = N - |I|` for `t < ζ`, `m(t) = 0` for `t ≥ ζ` (`CompSetting.mAct`, paper L795),
on the product space. -/
noncomputable def ext_mAct (I : Interaction) (N : ℕ) (ζ : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ → ℝ≥0∞)
    (t : ℝ≥0) (ω : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ) : ℕ :=
  if (t : ℝ≥0∞) < ζ ω then N - (Finset.univ.filter (fun i => (t : ℝ≥0∞) < ext_tau I N ζ i ω)).card else 0


/-- `CompSetting.mAct` after the relabelling `toSp`: the active-label count is the spelled-out `ext_mAct`. -/
theorem ext_mAct_eq {I : Interaction} {α Mα Λ : ℝ} {T : ℝ≥0} {c : StopConsts} {Cρ Cℓ : ℝ}
    (S : CompSetting I α Mα Λ T c Cρ Cℓ) (t : ℝ≥0) (ω : (Config S.N × (Fin S.N → C(ℝ≥0, Pos))) × ℝ) :
    S.mAct t (toSp ω) = ext_mAct I S.N (fun ω => S.ζ (toSp ω)) t ω := by
  unfold CompSetting.mAct CompSetting.Iact ext_mAct
  by_cases h : (t : ℝ≥0∞) < S.ζ (toSp ω)
  · simp only [h, ite_true]
    rfl
  · simp only [h, ite_false]

/-- The claim for one horizon `T`, one constant `C`, one threshold `N0` and one initial density `fIn`: for every Wiener
measure `W` and every `N ≥ N0`, there is a stopping time `ζ` of the product space (initial configuration `z0`, paths `w`,
threshold `e`) with the four conclusions. -/
def ext_occShellPart (I : Interaction) (T : ℝ≥0) (C : ℝ) (N0 : ℕ) (fIn : Phase → ℝ) : Prop :=
  ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W → ∀ N : ℕ, N0 ≤ N →
    ∃ ζ : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ → ℝ≥0∞, Measurable ζ ∧
      (∀ ω, ζ ω ≤ lifetime I ω.1.2 ω.1.1) ∧
      (((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod
          (ProbabilityTheory.expMeasure 1) {ω | ζ ω ≤ (T : ℝ≥0∞)}
        ≤ ENNReal.ofReal (C * failureRate I N)) ∧
      (∀ (i j : Fin N), i ≠ j → ∀ h : ℝ, (N : ℝ) ^ (-(2 / 3 : ℝ)) ≤ h → h ≤ (N : ℝ) ^ (-(3 / 8 : ℝ)) →
        ∫⁻ ω, (∫⁻ u in Icc (0 : ℝ) T, (if (u.toNNReal : ℝ≥0∞) < ζ ω then
            ENNReal.ofReal (jb ((solAt I ω.1.2 ω.1.1 u.toNNReal i).2 - (solAt I ω.1.2 ω.1.1 u.toNNReal j).2)) *
              (if rd I.geom (solAt I ω.1.2 ω.1.1 u.toNNReal i).1 (solAt I ω.1.2 ω.1.1 u.toNNReal j).1 ≤ 2 * h then 1 else 0)
            else 0))
          ∂(((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod
            (ProbabilityTheory.expMeasure 1))
          ≤ ENNReal.ofReal (C * h ^ 3)) ∧
      (∀ i j : Fin N, i ≠ j →
        ∫⁻ ω, pairOccupation I T ((N : ℝ) ^ (-(2 / 3 : ℝ))) ((N : ℝ) ^ (-(3 / 8 : ℝ))) i j ω.1.1 ω.1.2 (ζ ω)
          ∂(((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod
            (ProbabilityTheory.expMeasure 1))
          ≤ ENNReal.ofReal (C * (N : ℝ) ^ (2 / 3 : ℝ))) ∧
      (∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E → ∀ t : ℝ≥0, t ≤ T →
        ∫⁻ ω, (ext_mAct I N ζ t ω : ℝ≥0∞)
          ∂(((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod
            (ProbabilityTheory.expMeasure 1))
          ≤ ENNReal.ofReal (C * (N : ℝ) ^ 2 * ((N : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2))

/-- **The shell claim of the companion note**, stated for the original objects (`VPFP-occupation.tex`).

TeX L48-55: "For independent, identically distributed initial data the resulting path bound is
`\|P_N^{(k)}-P^{\otimes k}\|_{\TV} \lesssim \PP(\zeta\le T)+\sqrt{k/N^{1/3}}`. For attraction
`\PP(\zeta\le T)\lesssim1/\log N` by (3.5). For repulsion ... Then `\PP(\zeta\le T)\lesssim N^{-1/5}`."
TeX L60-61: "`\forall\, b\le h\le D,\qquad \E\int_0^{T\wedge\zeta}\ang u\ind_{r\le2h}\dif t\lesssim h^3`."
TeX L167-171: "For a pair starting outside `2b` to reach `b` by `T\wedge\zeta` ... Hence `\sup_{t\le T}\E m(t)\lesssim N^2 b^2`."
TeX L172-175: "`\E\int_0^{T\wedge\zeta}r^{-4}\ind_{b\le r<D}\dif t \lesssim\sum_{j\ge0}(2^j b)^{-1}\lesssim b^{-1}`."
Here `b = N^{-2/3}`, `D = N^{-3/8}` (TeX L46), and the four conclusions are: (0) the probability bound and the stop
`ζ ≤ lifetime`; (1) the shell bound; (2) the pair occupation bound; (3) the bound of `m(t)`.
For every `N ≥ N0`, with `N0`, `T`, `C` depending only on the interaction and the data `(α, Mα, Λ)`. -/
theorem occupation_shell_claim : ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α →
    ∃ (T : ℝ≥0) (C : ℝ) (N0 : ℕ), 0 < T ∧ 0 < C ∧ 3 ≤ N0 ∧
      ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn → ext_occShellPart I T C N0 fIn := by
  intro I α Mα Λ hα
  obtain ⟨Ts, c, hTs0, hTs1, hcOk, hstop⟩ := stop_exists_all I α Mα Λ hα
  obtain ⟨T1, Cρ, Cℓ, hT10, -, hsd⟩ := solution_data I α Mα Λ hα
  set T : ℝ≥0 := min Ts T1 with hTdef
  have hTs : T ≤ Ts := min_le_left _ _
  have hT1 : T ≤ T1 := min_le_right _ _
  have hTpos : 0 < T := lt_min hTs0 hT10
  have hT1' : T ≤ 1 := hTs.trans hTs1
  have hcT : c.Ok I T := hcOk.mono hTs
  obtain ⟨Cl, Nl, hl⟩ := labels_bound_note I occStar_holds α Mα Λ T c Cρ Cℓ
  obtain ⟨Cp, Np, hp⟩ := occ_pair_of (fun T c hc => occ_shell occStar_holds T c hc) T c hcT
  obtain ⟨Cs, Ns, hs⟩ := occ_shell occStar_holds T c hcT
  set C0 : ℝ := max (max c.C Cp) (max (max Cs Cl) 0) + 1 with hC0
  set N0 : ℕ := max 3 (max Nl (max Np Ns)) with hN0
  have hCc : c.C ≤ C0 := by
    have := le_max_left c.C Cp; have := le_max_left (max c.C Cp) (max (max Cs Cl) 0); linarith
  have hCp : Cp ≤ C0 := by
    have := le_max_right c.C Cp; have := le_max_left (max c.C Cp) (max (max Cs Cl) 0); linarith
  have hCs : Cs ≤ C0 := by
    have := le_max_left Cs Cl; have := le_max_left (max Cs Cl) 0
    have := le_max_right (max c.C Cp) (max (max Cs Cl) 0); linarith
  have hCl : Cl ≤ C0 := by
    have := le_max_right Cs Cl; have := le_max_left (max Cs Cl) 0
    have := le_max_right (max c.C Cp) (max (max Cs Cl) 0); linarith
  have hC0pos : 0 < C0 := by
    have := le_max_right (max Cs Cl) 0
    have := le_max_right (max c.C Cp) (max (max Cs Cl) 0); linarith
  have hNl : Nl ≤ N0 := (le_max_left _ _).trans (le_max_right _ _)
  have hNp : Np ≤ N0 := (le_max_left Np Ns).trans ((le_max_right Nl _).trans (le_max_right 3 _))
  have hNs : Ns ≤ N0 := (le_max_right Np Ns).trans ((le_max_right Nl _).trans (le_max_right 3 _))
  refine ⟨T, C0, N0, hTpos, hC0pos, le_max_left _ _, fun fIn hfIn => ?_⟩
  intro W hW N hN
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hNl' : Nl ≤ N := hNl.trans hN
  have hNp' : Np ≤ N := hNp.trans hN
  have hNs' : Ns ≤ N := hNs.trans hN
  have hprob : IsProbabilityMeasure (initialMeasure fIn) := initialMeasure_isProb hfIn
  have hW' : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have hexp : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  obtain ⟨ζ, hζ⟩ := hstop fIn hfIn W hW N hN3
  have hζT : IsGoodStop I T N fIn W c ζ := hζ.mono hTs
  have hmp := toSp_measurePreserving fIn N W
  have emb : MeasurableEmbedding (toSp (N := N)) := (toSpEquiv N).measurableEmbedding
  have hh0 : ∀ h : ℝ, (N : ℝ) ^ (-(2 / 3 : ℝ)) ≤ h → 0 ≤ h := fun h hh => le_trans (by positivity) hh
  refine ⟨fun ω => ζ (toSp ω), hζT.meas.comp emb.measurable, fun ω => hζT.le_life (toSp ω), ?_, ?_, ?_, ?_⟩
  · have h1 := hmp.measure_preimage_emb emb {p | ζ p ≤ (T : ℝ≥0∞)}
    have h2 : {ω | ζ (toSp ω) ≤ (T : ℝ≥0∞)} = toSp ⁻¹' {p | ζ p ≤ (T : ℝ≥0∞)} := rfl
    rw [h2, h1]
    refine hζT.prob.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right hCc (failureRate_nonneg I hN3)
  · intro i j hij h hh1 hh2
    have hsh := hs N fIn W ζ hNs' hζT i j hij h hh1 hh2
    have key := hmp.lintegral_comp_emb emb (fun p => ∫⁻ u in Icc (0 : ℝ) T, (if (u.toNNReal : ℝ≥0∞) < ζ p then
            ENNReal.ofReal (jb ((solAt I p.2 p.1.1 u.toNNReal i).2 - (solAt I p.2 p.1.1 u.toNNReal j).2)) *
              (if rd I.geom (solAt I p.2 p.1.1 u.toNNReal i).1 (solAt I p.2 p.1.1 u.toNNReal j).1 ≤ 2 * h then 1 else 0)
            else 0))
    refine (le_of_eq key).trans ?_
    exact hsh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCs (pow_nonneg (hh0 h hh1) 3)))
  · intro i j hij
    have key := hmp.lintegral_comp_emb emb (fun p => pairOccupation I T (bR N) (Dd N) i j p.1.1 p.2 (ζ p))
    refine (le_of_eq key).trans ?_
    refine (hp N fIn W ζ hNp' hζT i j hij).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right hCp (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · intro f E hsol t ht
    obtain ⟨hF, hE, hρ, -, hmarg⟩ := hsd T hTpos hT1 fIn hfIn f E hsol
    let S : CompSetting I α Mα Λ T c Cρ Cℓ :=
      { N := N, hN := hN3, fIn := fIn, f := f, W := W, ζ := ζ, hα := hα, hT := hTpos,
        hT1 := hT1', hc := hcT, hfIn := hfIn, hW := hW, hsol := ⟨E, hsol⟩, hstop := hζT,
        hρ := hρ, hF := hF, hE := hE, hmarg := fun t ht => hmarg W hW t ht }
    have hl' := hl S hNl' t ht
    have hpt : ∀ ω : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ,
        (ext_mAct I N (fun ω => ζ (toSp ω)) t ω : ℝ≥0∞) = ((S.mAct t (toSp ω) : ℕ) : ℝ≥0∞) :=
      fun ω => by rw [ext_mAct_eq]
    have key := hmp.lintegral_comp_emb emb (fun p => (S.mAct t p : ℝ≥0∞))
    calc ∫⁻ ω, (ext_mAct I N (fun ω => ζ (toSp ω)) t ω : ℝ≥0∞)
          ∂(((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod
            (ProbabilityTheory.expMeasure 1))
        = ∫⁻ ω, ((S.mAct t (toSp ω) : ℕ) : ℝ≥0∞)
          ∂(((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod
            (ProbabilityTheory.expMeasure 1)) := lintegral_congr fun ω => hpt ω
      _ = ∫⁻ p, (S.mAct t p : ℝ≥0∞) ∂S.P := key
      _ ≤ ENNReal.ofReal (Cl * (N : ℝ) ^ 2 * ((N : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2) := hl'
      _ ≤ ENNReal.ofReal (C0 * (N : ℝ) ^ 2 * ((N : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCl (sq_nonneg _))
            (sq_nonneg _))

end VPFPChaos.Endgame
