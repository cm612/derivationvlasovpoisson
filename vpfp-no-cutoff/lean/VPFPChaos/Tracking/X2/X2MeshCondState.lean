module

public import VPFPChaos.Tracking.X2.X2MeshCondBase

/-!
# X2: proposition bundling prefix facts for the conditional MGF cutoff proof

The prefix proof of `trkX2_condMGF_cut` produces local definitions and facts.
This module states their conjunction with the local definitions bound by `let`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Tracking VPFPChaos.Tracking.S1 CoulombCutoff MeasureTheory
  ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- Bundled prefix definitions and facts for `trkX2_condMGF_cut`. -/
noncomputable def MeshCondFacts (N : ℕ)
    (T : ℝ)
    (C0 : ℝ)
    (m : ℝ)
    (κ : ℝ)
    (L0 : ℝ)
    (ν : ℝ)
    (hT : 0 < T)
    (hm : 3 < m)
    (hκ : 0 < κ)
    (hν : 0 < ν)
    (hν1 : ν ≤ 1)
    (fIn : Phase → ℝ)
    (W : Measure C(ℝ≥0, Pos))
    (Eref : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (hData : IsData T C0 m κ ν fIn W Eref γ)
    [hμ0 : IsProbabilityMeasure (initialMeasure fIn)]
    (hN : 2 ≤ N)
    (hRange : InRange L0 ν N)
    (lam : ℝ)
    (f : Config N → ℝ)
    (carre : Config N → ℝ)
    (Crate : ℝ)
    (hCrate0 : 0 ≤ Crate)
    (hcarre : ∀ z, 0 ≤ carre z ∧ carre z ≤ Crate)
    (hGen_cont : ∀ (n : ℕ) (z : Config N), trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z → ContinuousAt (fun z : Config N => VPFPChaos.Dynkin.genK ν f z (forceC N z)) z)
    (hCarre_cont : ∀ (n : ℕ) (z : Config N), trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z → ContinuousAt carre z)
    (g : ℕ → Config N → ℝ)
    (rate : ℕ → Config N → (Fin N → Pos) → ℝ)
    (hg_cont : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n))
    (hg_cs : ∀ n, HasCompactSupport (g n))
    (hg_eq : ∀ n z, trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z → g n z = f z)
    (hrate_eq : ∀ n z β, trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z → rate n z β = lam * VPFPChaos.Dynkin.genK ν f z β + ν * lam ^ 2 * carre z)
    (hgen : ∀ n z β, VPFPChaos.Dynkin.genK ν (trkX2_expCut (g n) lam) z β = rate n z β * trkX2_expCut (g n) lam z)
    (s : ℝ)
    (t : ℝ)
    (hs0 : 0 ≤ s)
    (hst : s ≤ t)
    (htT : t ≤ T)
    (hcarre_meas : Measurable carre)
    : Prop :=
  let sNN : ℝ≥0 := ⟨s, hs0⟩
  let tNN : ℝ≥0 := ⟨t, le_trans hs0 hst⟩
  let I : Interaction := wholeI ν hν
  let μ : Measure (Config N) := Measure.pi fun _ : Fin N => initialMeasure fIn
  let hμ : IsProbabilityMeasure μ := inferInstance
  let P : Measure (Config N × Noise N) := sampleLaw N fIn W
  let Zcan : ℝ → Config N × Noise N → Config N :=
      fun u ω => trkX2_canZ I T hT μ hμ W hData.wiener ω u
  let ZcanN : ℝ≥0 → Config N × Noise N → Fin N → Phase :=
      fun u ω => Zcan (u : ℝ) ω
  let Ev : ℕ → Set (Config N × Noise N) := fun n => trkX2_goodEvent N ZcanN 0 T n
  let Zr : ℕ → ℝ≥0 → Config N × Noise N → Config N :=
      fun n t p => trkX2_regSolProc I N (trkX2_cutρ n) p t
  let ζ : ℕ → Config N × Noise N → ℝ≥0∞ :=
      fun n => trkX2_exitTime I N (trkX2_cutρ n) (trkX2_cutM n) (Zr n)
  let Cstop : ℕ → ℝ := fun n =>
      Classical.choose (trkX2_stoppedSys_exists (I := I) (N := N)
        (ρ := trkX2_cutρ n) (M := trkX2_cutM n) (trkX2_cutρ_pos n)
        (le_of_lt (trkX2_cutM_pos n)) μ W hData.wiener)
  let Zstop : ℕ → ℝ≥0 → Config N × Noise N → Fin N → Phase :=
      fun n t p i => Zr n (stopT (ζ n p) t) p i
  let bstop : ℕ → ℝ≥0 → Config N × Noise N → Fin N → Pos :=
      fun n t p i => if (t : ℝ≥0∞) < ζ n p then
        forceReg I N (trkX2_cutρ n) (Zr n t p) i else 0
  let ψ : ℕ → Config N → ℝ := fun n => trkX2_expCut (g n) lam
  let hg_isC3b : ∀ n, ∃ K, Dynkin.IsC3b (g n) K := fun n =>
    trkX2_isC3b_of_compactSupport (hg_cont n) (hg_cs n)
  let hψ_isC3b : ∀ n, ∃ K, Dynkin.IsC3b (ψ n) K := fun n =>
    trkX2_expCut_isC3b (hg_cont n) (hg_cs n) lam
  let Kg : ℕ → ℝ := fun n => Classical.choose (hg_isC3b n)
  let Kψ : ℕ → ℝ := fun n => Classical.choose (hψ_isC3b n)
  let Cc : ℕ → ℝ := fun n =>
      Real.exp (|lam| * |Kg n|) *
        ((N : ℝ) * Kψ n * (trkX2_cutM n + Cstop n + 3 * |ν|))
  let c : ℕ → ℝ≥0 → Config N × Noise N → ℝ := fun n u p =>
      if live (ζ n p) (u : ℝ) then
        rate n (Zstop n u p) (bstop n u p) else 0
  let A : ℕ → ℝ≥0 → Config N × Noise N → ℝ := fun n r p =>
      ∫ u in (0 : ℝ)..(r : ℝ), if live (ζ n p) u then
        rate n (Zr n (Real.toNNReal u) p)
          (forceReg I N (trkX2_cutρ n) (Zr n (Real.toNNReal u) p))
        else 0
  (sNN ≤ tNN) ∧
  ((sNN : ℝ) = s) ∧
  ((tNN : ℝ) = t) ∧
  (IsProbabilityMeasure P) ∧
  (P = μ.prod (Measure.pi fun _ : Fin N => W)) ∧
  (Solves T ν fIn W (fun ω u => Zcan u ω)) ∧
  (∀ n, MeasurableSet (Ev n)) ∧
  (∀ n, Ev n ⊆ Ev (n + 1)) ∧
  (∀ᵐ ω ∂P, ∃ n0, ∀ n ≥ n0, ω ∈ Ev n) ∧
  (∀ n ω, ω ∈ Ev n → ∀ u ∈ Icc (0 : ℝ) T,
      trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) (Zcan u ω)) ∧
  (∀ n, IsRegProcess (regKernel I (trkX2_cutρ n)) id I.σ μ W (Zr n)) ∧
  (∀ n, StoppedSys (le_refl N) I.σ μ W (ζ n)
      (fun t p i => Zr n (stopT (ζ n p) t) p i)
      (fun t p i => if (t : ℝ≥0∞) < ζ n p then
        forceReg I N (trkX2_cutρ n) (Zr n t p) i else 0)
      (Cstop n) (trkX2_cutM n)) ∧
  (∀ n, StoppedSys (le_refl N) ν μ W (ζ n) (Zstop n) (bstop n)
      (Cstop n) (trkX2_cutM n)) ∧
  (∀ n, ∃ K, Dynkin.IsC3b (g n) K) ∧
  (∀ n, ∃ K, Dynkin.IsC3b (ψ n) K) ∧
  (∀ n, Dynkin.IsC3b (g n) (Kg n)) ∧
  (∀ n, Dynkin.IsC3b (ψ n) (Kψ n)) ∧
  (∀ n, 0 ≤ Kψ n) ∧
  (∀ n, 0 ≤ Cc n) ∧
  (∀ (n : ℕ) (z : Config N) (β : Fin N → Pos),
      rate n z β = Dynkin.genK ν (ψ n) z β / ψ n z) ∧
  (∀ n, Continuous fun q : Config N × (Fin N → Pos) =>
      rate n q.1 q.2) ∧
  (∀ n, Measurable fun q : ℝ≥0 × Config N × Noise N =>
      c n q.1 q.2) ∧
  (∀ (n : ℕ) (u : ℝ≥0),
      MeasurableSet[filt (U := Config N) (N := N) u]
        {p : Config N × Noise N | live (ζ n p) (u : ℝ)}) ∧
  (∀ (n : ℕ) (u : ℝ≥0),
      StronglyMeasurable[filt (U := Config N) (N := N) u]
        (fun p => c n u p)) ∧
  (∀ (n : ℕ) (u : ℝ≥0) (p : Config N × Noise N),
      |c n u p| ≤ Cc n) ∧
  (∀ (n : ℕ) (u : ℝ≥0) (p : Config N × Noise N), live (ζ n p) u →
      |rate n (Zr n u p) (forceReg I N (trkX2_cutρ n) (Zr n u p))| ≤ Cc n) ∧
  (∀ (n : ℕ) (r : ℝ≥0),
      Measurable[filt (U := Config N) (N := N) r] (A n r)) ∧
  (∀ (n : ℕ) (p : Config N × Noise N) (r : ℝ≥0),
      A n r p = ∫ u in (0 : ℝ)..(r : ℝ),
        if live (ζ n p) u then c n u.toNNReal p else 0)

/-- Intermediate four facts of the cutoff proof. -/
noncomputable def MeshCondMid (N : ℕ)
    (T : ℝ)
    (C0 : ℝ)
    (m : ℝ)
    (κ : ℝ)
    (L0 : ℝ)
    (ν : ℝ)
    (hT : 0 < T)
    (hm : 3 < m)
    (hκ : 0 < κ)
    (hν : 0 < ν)
    (hν1 : ν ≤ 1)
    (fIn : Phase → ℝ)
    (W : Measure C(ℝ≥0, Pos))
    (Eref : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (hData : IsData T C0 m κ ν fIn W Eref γ)
    [hμ0 : IsProbabilityMeasure (initialMeasure fIn)]
    (hN : 2 ≤ N)
    (hRange : InRange L0 ν N)
    (lam : ℝ)
    (f : Config N → ℝ)
    (carre : Config N → ℝ)
    (Crate : ℝ)
    (hCrate0 : 0 ≤ Crate)
    (hcarre : ∀ z, 0 ≤ carre z ∧ carre z ≤ Crate)
    (hGen_cont : ∀ (n : ℕ) (z : Config N), trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z → ContinuousAt (fun z : Config N => VPFPChaos.Dynkin.genK ν f z (forceC N z)) z)
    (hCarre_cont : ∀ (n : ℕ) (z : Config N), trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z → ContinuousAt carre z)
    (g : ℕ → Config N → ℝ)
    (rate : ℕ → Config N → (Fin N → Pos) → ℝ)
    (hg_cont : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n))
    (hg_cs : ∀ n, HasCompactSupport (g n))
    (hg_eq : ∀ n z, trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z → g n z = f z)
    (hrate_eq : ∀ n z β, trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z → rate n z β = lam * VPFPChaos.Dynkin.genK ν f z β + ν * lam ^ 2 * carre z)
    (hgen : ∀ n z β, VPFPChaos.Dynkin.genK ν (trkX2_expCut (g n) lam) z β = rate n z β * trkX2_expCut (g n) lam z)
    (s : ℝ)
    (t : ℝ)
    (hs0 : 0 ≤ s)
    (hst : s ≤ t)
    (htT : t ≤ T)
    (hcarre_meas : Measurable carre)
    : Prop :=
      let sNN : ℝ≥0 := ⟨s, hs0⟩
      let tNN : ℝ≥0 := ⟨t, le_trans hs0 hst⟩
      let I : Interaction := wholeI ν hν
      let μ : Measure (Config N) := Measure.pi fun _ : Fin N => initialMeasure fIn
      let hμ : IsProbabilityMeasure μ := inferInstance
      let P : Measure (Config N × Noise N) := sampleLaw N fIn W
      let Zcan : ℝ → Config N × Noise N → Config N :=
        fun u ω => trkX2_canZ I T hT μ hμ W hData.wiener ω u
      let ZcanN : ℝ≥0 → Config N × Noise N → Fin N → Phase :=
        fun u ω => Zcan (u : ℝ) ω
      let Ev : ℕ → Set (Config N × Noise N) := fun n => trkX2_goodEvent N ZcanN 0 T n
      let Zr : ℕ → ℝ≥0 → Config N × Noise N → Config N :=
        fun n t p => trkX2_regSolProc I N (trkX2_cutρ n) p t
      let ζ : ℕ → Config N × Noise N → ℝ≥0∞ :=
        fun n => trkX2_exitTime I N (trkX2_cutρ n) (trkX2_cutM n) (Zr n)
      let Cstop : ℕ → ℝ := fun n =>
        Classical.choose (trkX2_stoppedSys_exists (I := I) (N := N)
          (ρ := trkX2_cutρ n) (M := trkX2_cutM n) (trkX2_cutρ_pos n)
          (le_of_lt (trkX2_cutM_pos n)) μ W hData.wiener)
      let Zstop : ℕ → ℝ≥0 → Config N × Noise N → Fin N → Phase :=
        fun n t p i => Zr n (stopT (ζ n p) t) p i
      let bstop : ℕ → ℝ≥0 → Config N × Noise N → Fin N → Pos :=
        fun n t p i => if (t : ℝ≥0∞) < ζ n p then
          forceReg I N (trkX2_cutρ n) (Zr n t p) i else 0
      let ψ : ℕ → Config N → ℝ := fun n => trkX2_expCut (g n) lam
      let hg_isC3b : ∀ n, ∃ K, Dynkin.IsC3b (g n) K := fun n =>
        trkX2_isC3b_of_compactSupport (hg_cont n) (hg_cs n)
      let hψ_isC3b : ∀ n, ∃ K, Dynkin.IsC3b (ψ n) K := fun n =>
        trkX2_expCut_isC3b (hg_cont n) (hg_cs n) lam
      let Kg : ℕ → ℝ := fun n => Classical.choose (hg_isC3b n)
      let Kψ : ℕ → ℝ := fun n => Classical.choose (hψ_isC3b n)
      let Cc : ℕ → ℝ := fun n =>
        Real.exp (|lam| * |Kg n|) *
          ((N : ℝ) * Kψ n * (trkX2_cutM n + Cstop n + 3 * |ν|))
      let c : ℕ → ℝ≥0 → Config N × Noise N → ℝ := fun n u p =>
        if live (ζ n p) (u : ℝ) then
          rate n (Zstop n u p) (bstop n u p) else 0
      let A : ℕ → ℝ≥0 → Config N × Noise N → ℝ := fun n r p =>
        ∫ u in (0 : ℝ)..(r : ℝ), if live (ζ n p) u then
          rate n (Zr n (Real.toNNReal u) p)
            (forceReg I N (trkX2_cutρ n) (Zr n (Real.toNNReal u) p))
          else 0
  (∀ (n : ℕ) (G : Config N × Noise N → ℝ),
      Measurable[filt (U := Config N) (N := N) sNN] G →
      (∃ B, ∀ p, |G p| ≤ B) →
      ∫ p, G p * (Real.exp (-A n tNN p) *
          trkX2_expCut (g n) lam (Zstop n tNN p)) ∂P
        = ∫ p, G p * (Real.exp (-A n sNN p) *
            trkX2_expCut (g n) lam (Zstop n sNN p)) ∂P) ∧
  (∀ᵐ p ∂P, ∀ (n : ℕ), p ∈ Ev n →
      ∀ u ∈ Icc (0 : ℝ) T,
        live (ζ n p) u ∧
        Zr n (Real.toNNReal u) p = Zcan u p ∧
        Zstop n (Real.toNNReal u) p = ZcanN (Real.toNNReal u) p ∧
        bstop n (Real.toNNReal u) p = forceC N (Zcan u p)) ∧
  (∀ (n : ℕ), ∀ᵐ p ∂P, p ∈ Ev n → ∀ u ∈ Icc (sNN : ℝ) (tNN : ℝ),
      Zstop n (Real.toNNReal u) p = ZcanN (Real.toNNReal u) p) ∧
  (∀ (n : ℕ), ∀ᵐ p ∂P, p ∈ Ev n → A n tNN p - A n sNN p =
      lam * (∫ u in (sNN : ℝ)..(tNN : ℝ),
        VPFPChaos.Dynkin.genK ν f (Zstop n (Real.toNNReal u) p)
          (forceC N (Zstop n (Real.toNNReal u) p)))
      + ν * lam ^ 2 * (∫ u in (sNN : ℝ)..(tNN : ℝ),
          carre (Zstop n (Real.toNNReal u) p)))

/-- Final conclusion of `trkX2_condMGF_cut`, with theorem binders explicit. -/
noncomputable def MeshCondResult (N : ℕ)
    (T : ℝ)
    (C0 : ℝ)
    (m : ℝ)
    (κ : ℝ)
    (L0 : ℝ)
    (ν : ℝ)
    (hT : 0 < T)
    (hm : 3 < m)
    (hκ : 0 < κ)
    (hν : 0 < ν)
    (hν1 : ν ≤ 1)
    (fIn : Phase → ℝ)
    (W : Measure C(ℝ≥0, Pos))
    (Eref : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (hData : IsData T C0 m κ ν fIn W Eref γ)
    [hμ0 : IsProbabilityMeasure (initialMeasure fIn)]
    (hN : 2 ≤ N)
    (hRange : InRange L0 ν N)
    (lam : ℝ)
    (f : Config N → ℝ)
    (carre : Config N → ℝ)
    (Crate : ℝ)
    (hCrate0 : 0 ≤ Crate)
    (hcarre : ∀ z, 0 ≤ carre z ∧ carre z ≤ Crate)
    (hGen_cont : ∀ (n : ℕ) (z : Config N), trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z → ContinuousAt (fun z : Config N => VPFPChaos.Dynkin.genK ν f z (forceC N z)) z)
    (hCarre_cont : ∀ (n : ℕ) (z : Config N), trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z → ContinuousAt carre z)
    (g : ℕ → Config N → ℝ)
    (rate : ℕ → Config N → (Fin N → Pos) → ℝ)
    (hg_cont : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n))
    (hg_cs : ∀ n, HasCompactSupport (g n))
    (hg_eq : ∀ n z, trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z → g n z = f z)
    (hrate_eq : ∀ n z β, trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z → rate n z β = lam * VPFPChaos.Dynkin.genK ν f z β + ν * lam ^ 2 * carre z)
    (hgen : ∀ n z β, VPFPChaos.Dynkin.genK ν (trkX2_expCut (g n) lam) z β = rate n z β * trkX2_expCut (g n) lam z)
    (s : ℝ)
    (t : ℝ)
    (hs0 : 0 ≤ s)
    (hst : s ≤ t)
    (htT : t ≤ T)
    (hcarre_meas : Measurable carre)
    : Prop :=
  Integrable (fun ω => Real.exp (lam * trkX2_martWin ν f (fun u ω' => trkX2_canZ (wholeI ν hν) T hT (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W hData.wiener ω' (u : ℝ)) s t ω)) (sampleLaw N fIn W) ∧ ((sampleLaw N fIn W)[ fun ω => Real.exp (lam * trkX2_martWin ν f (fun u ω' => trkX2_canZ (wholeI ν hν) T hT (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W hData.wiener ω' (u : ℝ)) s t ω) | VPFPChaos.Dynkin.filt (U := Config N) (N := N) (Real.toNNReal s)]) ≤ᵐ[sampleLaw N fIn W] fun _ => Real.exp (ν * lam ^ 2 * Crate * (t - s))

end VPFPChaos.Tracking.X2
