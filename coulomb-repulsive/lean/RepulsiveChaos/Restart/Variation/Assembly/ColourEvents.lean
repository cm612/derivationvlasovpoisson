module

public import RepulsiveChaos.Restart.Variation.Assembly.Events
public import RepulsiveChaos.Restart.Variation.Assembly.Lists
public import RepulsiveChaos.Restart.Variation.Assembly.Measurable
public import RepulsiveChaos.Restart.Variation.ImpulseMeas

@[expose] public section
namespace RepulsiveChaos.VariationAssembly
open MeasureTheory Set Finset Classical

/-- (VF2) The colouring events for the concrete objects. -/
theorem vt11_colour_events (δ σ T pad Cdata cdata a₀ Csh ball' B C₁ Cb Cdel : ℝ) (Kb Kdel : ℕ)
    (tuning : StepTuning)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) (hCsh : 0 < Csh)
    (hball : 8 ≤ ball') (hB : 0 < B) (hC₁ : 0 < C₁) (hCb : 0 < Cb) (hCdel : 0 < Cdel) :
    ∃ η₅ η₆ : ℝ, 0 < η₅ ∧ 0 < η₆ ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ)
      (back late : Bool) (sh : RestartShell), N₀ ≤ N →
      VTSetting δ σ T pad Cdata cdata Csh tuning N f φ a b sh →
      ∀ GJ : Finset (Fin N) → Set (Config N), (∀ J, SampleGood δ (a₀+2) 1 (productLaw f b N) (GJ J)) →
      ∃ G G' : Set (Config N), SampleGood δ (a₀+1) 1 (productLaw f b N) G ∧
        SampleGood δ (a₀+1) 1 (productLaw f b N) G' ∧
        (∀ Z ∈ G, ((Finset.univ.filter (fun κ : Fin N → Bool => Z ∉ GJ (colourT κ))).card : ℝ) <
          (N:ℝ)^(-100:ℤ)*2^N) ∧
        ∀ Z ∈ G', ∀ S : Finset (Fin N),
          ((N-S.card:ℕ):ℝ) ≤ Cb*logScale N^Kb*likelihoodScale δ N+Cdel*logScale N^Kdel*likelihoodScale δ N →
          ((Finset.univ.filter (fun κ : Fin N → Bool =>
            Z ∈ sigEvent δ (δ/24) η₅ (markLaw f b) (shellGradient δ N late sh f φ b)
                (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ) κ S ∨
            Z ∈ posEvent δ (δ/24) η₆ (markLaw f b) (costClamp δ N late sh ball' φ b)
                (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ) κ S)).card : ℝ) <
            (N:ℝ)^(-100:ℤ)*2^N := by
  obtain ⟨η₅, η₆, hη₅, hη₆, hcol⟩ := colour_tail_union δ hδ hδ' (δ/24) (by linarith)
  obtain ⟨Nc, hNc⟩ := hcol a₀ (Cb+Cdel) (max Kb Kdel) ha₀ (by linarith)
  obtain ⟨Ng, hNg⟩ := class_events_good δ hδ hδ' a₀
  obtain ⟨Bg, Bm, Cgg, BI, hBg, hBm, hCgg, hBI, Nf, hF⟩ :=
    vt_shell_facts δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball' hball
  refine ⟨η₅, η₆, hη₅, hη₆, max (max Nc Ng) Nf, ?_⟩
  intro N f φ a b back late sh hN hVS GJ hGJ
  have hN' := hN
  simp only [max_le_iff] at hN'
  obtain ⟨⟨hNc', hNg'⟩, hNf'⟩ := hN'
  have hS := hVS.shell
  have hN2 : 2 ≤ N := hS.two_le
  have hN1 : 1 ≤ N := by omega
  have hbW : b ∈ paddedWindow T pad := stop_padded hS.data ⟨hVS.ha.1.trans hVS.hb.1, hVS.hb.2⟩
  have haW : a ∈ paddedWindow T pad := stop_padded hS.data hVS.ha
  obtain ⟨hprob, hprod⟩ := markLaw_facts hS.data b hbW
  haveI := hprob
  have hprodEq : productLaw f b N = Measure.pi fun _ : Fin N => markLaw f b := hprod N
  rw [hprodEq]
  have hGJ' : ∀ J, SampleGood δ (a₀+2) 1 (Measure.pi fun _ : Fin N => markLaw f b) (GJ J) := by
    intro J
    have h := hGJ J
    rwa [hprodEq] at h
  obtain ⟨G₁, hG₁, hcard⟩ := hNg N hNg' (markLaw f b) GJ hGJ'
  have hsh := hF N f φ b late sh hNf' hS
  have hε : 0 < coreRadius δ N := coreRadius_pos hN1 δ
  have hσ1 : σ < 1 := by linarith
  have himp := impulse_uncurry_measurable hS.data hS.flow.1 δ σ N hε hσ hσ1 haW hbW hVS.hb.1 back
  obtain ⟨-, hcM, hwM⟩ := coefficient_measurable δ σ back (shellEll δ N late sh.r)
    (B*(spacingD N)^2) f φ a b himp
  have hL1 : 1 ≤ logScale N := outer_logScale_one_le hN2
  have hLpos : 0 ≤ logScale N := by linarith
  have hp : 0 ≤ likelihoodScale δ N := by unfold likelihoodScale; positivity
  have hBud0 : 0 ≤ Cb*logScale N^Kb*likelihoodScale δ N + Cdel*logScale N^Kdel*likelihoodScale δ N :=
    add_nonneg (mul_nonneg (mul_nonneg hCb.le (pow_nonneg hLpos _)) hp)
      (mul_nonneg (mul_nonneg hCdel.le (pow_nonneg hLpos _)) hp)
  have hBudle : Cb*logScale N^Kb*likelihoodScale δ N + Cdel*logScale N^Kdel*likelihoodScale δ N ≤
      (Cb+Cdel)*logScale N^(max Kb Kdel)*likelihoodScale δ N := by
    have h1 := scale_le (logScale N) Cb Cb (likelihoodScale δ N) Kb (max Kb Kdel) hL1 hCb.le le_rfl
      (le_max_left _ _) hp
    have h2 := scale_le (logScale N) Cdel Cdel (likelihoodScale δ N) Kdel (max Kb Kdel) hL1 hCdel.le le_rfl
      (le_max_right _ _) hp
    have e : (Cb+Cdel)*logScale N^(max Kb Kdel)*likelihoodScale δ N =
        Cb*logScale N^(max Kb Kdel)*likelihoodScale δ N + Cdel*logScale N^(max Kb Kdel)*likelihoodScale δ N := by
      ring
    linarith
  obtain ⟨G₂, hG₂, hG₂pred⟩ := hNc N hNc' (markLaw f b) (shellGradient δ N late sh f φ b)
    hsh.g_meas ⟨_, hsh.g_sup⟩ hsh.g_cen (fun z z' s => costClamp δ N late sh ball' φ b z z' s)
    hsh.M_meas hsh.M_nn hsh.M_int
    (fun κ Z i => classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ Z i)
    (fun κ Z Z' i h => (class_dep δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ Z Z' i h).1)
    (fun κ => hcM κ)
    (fun κ Z i => classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ Z i)
    (fun κ Z Z' i h => (class_dep δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ Z Z' i h).2)
    (fun κ => hwM (4*C₁) κ)
    _ hBud0 hBudle
  refine ⟨G₁, G₂, hG₁, hG₂, hcard, fun Z hZ S hS' => hG₂pred Z hZ S hS'⟩

end RepulsiveChaos.VariationAssembly
