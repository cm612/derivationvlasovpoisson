module

public import ChaosF.Section7.Proofs.ArrHatAdjProof

public import ChaosF.Section7.Proofs.ArrHatAdj
public import ChaosF.Section7.Proofs.HatTestsPairJets
public import ChaosF.Section7.Proofs.HatTestsCoarse
public import ChaosF.Section7.Proofs.ArrProbeScales
public import ChaosF.Section7.Proofs.ArrProbeMotion
public import ChaosF.Section6.Proofs.OffsetDensity
public import ChaosF.Section6.Proofs.OffsetsToProduct

/-! # Coarse components for translated fine visits -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

/-- Physical coarse encounter at the actual translated visiting time. -/
def w2_hat_StrongNear (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
    F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
    F.OffGood N L.I.a a fun Zh ξ =>
      let Z := shift Zh ξ
      ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
      ∀ z ≤ scRho N, ∀ i ∉ O, ∀ j ∉ O, Fine F L false Z (arr_hat_y F L χ Zh Z) κ z (Icc L.I.b L.T') i j →
        ∃ t ∈ Icc L.I.b L.T', ‖(F.rel L.I.a Z i j t).1‖ ≤ 20*scRf N

private theorem w2_hat_strong_near_visit {N : ℕ} (F : Pred) (L : Restart N) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (χ : ℝ → ℝ) (hκ : 0 ≤ κ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hs : 2 * Cf * scTau N + 2 * (scRf N / scTau N) ≤ scBf N / 2)
    (hRbf : 16 * scRf N ≤ scBf N) (hκR : (2 * κ) * scRho N ≤ scRf N)
    (Zh : Config N) (ξ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1)
    (i j : Fin N) (z : ℝ) (hz : z ≤ scRho N)
    (hjet : i ≠ j → scBf N/4 ≤ spd F L false Zh i j →
      F.mult L.I.a (shift Zh ξ) i j ≠ 0 → ∀ t ∈ Icc L.I.b L.T',
      ‖Qhat F L χ Zh (shift Zh ξ) i j t‖ ≤ scRf N/2)
    (hf : Fine F L false (shift Zh ξ) (arr_hat_y F L χ Zh (shift Zh ξ)) κ z
      (Icc L.I.b L.T') i j) :
    ∃ t ∈ Icc L.I.b L.T', ‖(F.rel L.I.a (shift Zh ξ) i j t).1‖ ≤ 20*scRf N := by
  let Z := shift Zh ξ
  obtain ⟨hne, hfast, t, ht, hy⟩ := hf
  have hfast' := (arr_probe_motion L.I.a Zh P Bs T pad Cf cf hF hexp hs hRbf ξ hξ i j hfast).1
  let Q := if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
  have hR : 0 ≤ scRf N := by unfold scRf powScale; positivity
  have hQ : ‖Q‖ ≤ scRf N / 2 := by
    by_cases hm : F.mult L.I.a Z i j = 0
    · simpa only [Q, ite_eq_left hm, norm_zero] using (div_nonneg hR (by norm_num : 0 ≤ (2 : ℝ)))
    · simpa only [Q, ite_eq_right hm] using hjet hne hfast' hm t ht
  have hy' : ‖ypos F L false Z i j t + Q‖ ≤ κ*z := hy
  have hy₀ := norm_sub_le (ypos F L false Z i j t + Q) Q
  rw [add_sub_cancel_right] at hy₀
  have hrad := mul_le_mul_of_nonneg_left hz hκ
  have ht' : t ∈ Icc L.I.a F.θ := ⟨hL.order.trans ht.1, ht.2.trans hL.stop⟩
  have herr := (cap_pred_rel_errors L.I.a Z P Bs T pad Cf cf hF i j t ht').1
  change ‖ypos F L false Z i j t - (F.rel L.I.a Z i j t).1‖ ≤ _ at herr
  have htα : t ∈ Icc F.α F.θ := ⟨hL.start.trans ht'.1, ht'.2⟩
  have htriangle := norm_sub_le (ypos F L false Z i j t)
    (ypos F L false Z i j t - (F.rel L.I.a Z i j t).1)
  rw [sub_sub_cancel] at htriangle
  exact ⟨t,ht,by linarith⟩

theorem w2_hat_strong_near (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) :
    w2_hat_StrongNear P Bs T pad Cf cf κ χ := by
  intro a ha
  obtain ⟨C, hC, m, Nc, hco⟩ := hat_tests_coarse_event P hP Bs T pad Cf cf 20 le_rfl a ha
  obtain ⟨Nj, hjets⟩ := arr_hat_jets P hP χ hχ Bs T pad Cf cf 20 le_rfl C m
  obtain ⟨_, _, Nd, hd⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨Ns, hsc⟩ := arr_probe_scales Cf (2 * κ) (by linarith) Bs
  refine ⟨C, hC, m, Nc + Nj + Nd + Ns, ?_⟩
  intro F N L hn hF ho
  obtain ⟨G, hG, hcoarse⟩ := hco F N L.I.a (by omega) hF
  obtain ⟨_, hprob, hunit, _⟩ := hd F N L.I.a (by omega) hF
  obtain ⟨hexp, _, hκR, _, hs, hRbf⟩ := hsc N (by omega) hF.two
  obtain ⟨Λ, hL, hRest⟩ := ho
  let U : Set (Fin N → Pos) := {ξ | ∀ k, ‖ξ k‖ ≤ 1}
  have hU : MeasurableSet U := by
    have he : U = ⋂ k : Fin N, {ξ : Fin N → Pos | ‖ξ k‖ ≤ 1} := by
      ext ξ
      simp [U]
    rw [he]
    exact MeasurableSet.iInter fun k => measurableSet_le (measurable_pi_apply k).norm measurable_const
  refine ⟨G ×ˢ U, hG.1.prod hU, ?_, G, hG.1, ?_, ?_⟩
  · rintro ⟨Zh, ξ⟩ ⟨hZh, hξ⟩
    dsimp only
    obtain ⟨S, hS⟩ := hcoarse Zh hZh
    refine ⟨Sᶜ, hS.missing, ?_⟩
    intro z hz i hi j hj hf
    have hi' : i ∈ S := by simpa using hi
    have hj' : j ∈ S := by simpa using hj
    apply w2_hat_strong_near_visit F L P Bs T pad Cf cf κ χ (by linarith) hF hL hexp hs hRbf hκR Zh ξ hξ i j z hz _ hf
    intro hne hfast hm t ht
    exact (hjets F N L (by omega) hF ⟨Λ, hL, hRest⟩ Zh S hS i hi' j hj' hne hfast
      ⟨ξ, hξ, hm⟩ ξ hξ t ht).1
  · simpa only [one_mul] using hG.2
  · intro Zh hZh
    let (i : Fin N) : IsProbabilityMeasure (F.offLaw N L.I.a (Zh i)) := hprob _
    have h := op_unit_ae (ν := fun i => F.offLaw N L.I.a (Zh i)) (fun i => hunit (Zh i))
    have he : {ξ | (Zh, ξ) ∉ G ×ˢ U} = {ξ | ¬ ∀ k, ‖ξ k‖ ≤ 1} := by
      ext ξ
      simp [U, hZh]
    rw [he, ae_iff.mp h]
    exact zero_le

end ChaosF.Proofs
