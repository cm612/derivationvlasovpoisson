module

public import RieszChaos.ProofsB.SignCore.SgeDetGeom
public import RieszChaos.ProofsB.SignCore.SgeDetJacStep
public import RieszChaos.ProofsB.SignCore.SgeDetPathStep

/-! # Local geometric estimates at the inserted mark -/

@[expose] public section

open Set

namespace RieszChaos.ProofsB

set_option maxHeartbeats 790000 in
theorem sge_det_contract {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {s : ℝ} {N : ℕ} {Z : Config N}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hN : 1 ≤ N) (hs : s ∈ Icc 0 T) (hT : 0 ≤ T)
    (hgood : PredictionGoodRow 1 α T f χ row flow s N Z)
    (n : ℕ) (i j : Fin N) (hij : i ≠ j)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ2 : PredictionScaledForceDerivInput α χ row N (signB row N) 2)
    (H : ∀ t : ℕ, ScaledPathDerivInput (signBPrime row N) (signH row N)
      (signB row N) (testedFamily α χ row flow.Φ n s N i j j Z t) 1)
    (hJcont : ∀ t : ℕ, ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j j Z t) q) z) (Icc 0 (signH row N)))
    {D E₀ E₁ L : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E₀) :
    let b := signBPrime row N
    let h := signH row N
    let z := scalePhase b h (Z j)
    let P := fun t q => testedPath α χ row flow.Φ n s N i j j t q Z
    let B := fun k q => backgroundPath α χ row flow.Φ n s N i j n k q Z
    let I := fun k q => independentPath flow.Φ s q (Z k)
    let J := fun t q => fderiv ℝ (scaledPath b h
      (testedFamily α χ row flow.Φ n s N i j j Z t) q) z
    let R := predictionTarget row N 0
    (∀ t q, q ∈ Icc 0 h → ‖J t q‖ ≤ D) →
    (∀ t q, q ∈ Icc 0 h → ‖scalePhase b h (P t q - I j q)‖ ≤ E₀) →
    (∀ k q, q ∈ Icc 0 h → ‖scalePhase b h (B k q - I k q)‖ ≤ E₁) →
    b * (E₀ + E₁) * (predictionP row + 1) ≤ signB row N / 2 →
    0 ≤ L →
    9 * (hQ2.C 2 * (b / signB row N) * D + hQ1.C 1) * R ≤ L →
    ∀ t : ℕ,
      (∀ q ∈ Icc 0 h, ‖scalePhase b h (P (t + 1) q - P t q)‖ ≤
        max E₀ (2 * D) * L ^ t) ∧
      (∀ q ∈ Icc 0 h, ‖J (t + 1) q - J t q‖ ≤ max E₀ (2 * D) * L ^ t) := by
  intro b h z P B I J R hJ hPclose hBclose hε hL hcoeff
  have hb : 0 < b := signBPrime_pos' row hN
  have hh : 0 < h := signH_pos'' row hN
  have hl : 0 < signB row N := signB_pos' row hN
  have hun (k : Fin N) :
      unscalePhase (signBPrime row N) (signH row N)
        (scalePhase (signBPrime row N) (signH row N) (Z k)) = Z k :=
    unscalePhase_scalePhase hb.ne' hh.ne' _
  have hR : 0 ≤ R := (predictionTarget_pos row hrow hN 0).le
  have hcontP (t : ℕ) : ContinuousOn (P t) (Icc 0 h) :=
    continuousOn_testedPath_all flow.characteristic hχ hrow hN hs hT n i j j Z t
  have hcontB : ∀ k, ContinuousOn (B k) (Icc 0 h) :=
    continuousOn_backgroundPath_final flow.characteristic hχ hrow hN hs hT n i j Z
  have hclose (t : ℕ) (k : Fin N) (q : ℝ) (hq : q ∈ Icc 0 h) :
      ‖scalePhase b h (P t q - B k q) - scalePhase b h (I j q - I k q)‖ ≤ E₀ + E₁ := by
    have htri := norm_sub_le (scalePhase b h (P t q - I j q)) (scalePhase b h (B k q - I k q))
    simp only [scalePhase_sub] at htri ⊢
    have heq : (scalePhase b h (P t q) - scalePhase b h (B k q)) -
        (scalePhase b h (I j q) - scalePhase b h (I k q)) =
        (scalePhase b h (P t q) - scalePhase b h (I j q)) -
        (scalePhase b h (B k q) - scalePhase b h (I k q)) := by abel
    rw [heq]
    refine htri.trans ?_
    simpa only [scalePhase_sub] using (add_le_add (hPclose t q hq) (hBclose k q hq))
  let A := 9 * hQ1.C 1 * R
  let F := 9 * (hQ2.C 2 * (b / signB row N) * D) * R
  have hAF : F + A ≤ L := by
    dsimp [F, A]
    nlinarith only [hcoeff]
  have hF : 0 ≤ F := by
    have h₂ := hQ2.C_nonneg 2
    dsimp [F]
    positivity
  have hA : A ≤ L := (le_add_of_nonneg_left hF).trans hAF
  apply sge_det_geom (U := Icc 0 h) (A := A) (B := F) (C := A) hL hA hAF
  · intro q hq
    have heq : P 0 q = I j q := rfl
    rw [heq]
    exact (hPclose 1 q hq).trans (le_max_left _ _)
  · intro q hq
    exact (norm_sub_le _ _).trans (((add_le_add (hJ 1 q hq) (hJ 0 q hq)).trans_eq
      (by ring : D + D = 2 * D)).trans (le_max_right _ _))
  · intro t d hp q hq
    have hd₀ : 0 ≤ d := (norm_nonneg _).trans (hp 0 ⟨le_rfl, hh.le⟩)
    exact sge_det_path_step flow hχ hrow hd hN hs hgood n i j hij hQ1 hε
      hcontP hcontB hclose t hd₀ hp q hq
  · intro t d hp hj q hq
    have hd₀ : 0 ≤ d := (norm_nonneg _).trans (hp 0 ⟨le_rfl, hh.le⟩)
    have hr := sge_det_good_row flow hN hgood hij
    have hstep := sge_det_jac_step flow.characteristic hχ hrow hd hN hs hT
      n i j j Z (Or.inr rfl) hQ1 hQ2 (t := t) H hJcont z (R := R) hD hd₀ hd₀ hε
      (by simpa only [z, b, h, hun] using hr)
      (fun t k q hq => by
        simpa only [scaledRelativePath, scaledPath, z, b, h, hun, testedFamily, Function.update_eq_self, P, B, I, scalePhase_sub]
          using hclose t k q hq)
      hJ
      (fun q hq => by simpa only [scaledPath, z, b, h, hun, testedFamily, Function.update_eq_self, P,
        scalePhase_sub] using hp q hq)
      hj q hq
    refine hstep.trans (le_of_eq ?_)
    dsimp [F, A, b]
    ring
  · exact hE.trans (le_max_left _ _)

#print axioms sge_det_contract

end RieszChaos.ProofsB
