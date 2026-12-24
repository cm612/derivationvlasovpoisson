module
public import ChaosF.Section6.Proofs.RestoreFixedTime
public import ChaosF.Section6.Proofs.OffsetDensity
public import ChaosF.Section6.Proofs.ProbeNearIdentity

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory Metric ChaosF.Proofs
open scoped ENNReal NNReal

theorem restore_fixed_time_law (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (n : ℕ) (M : Fin n → Fin N × Fin N),
      IsMatching M → ∀ (ξ : Fin N → Pos) (p : Fin n → Prop) [DecidablePred p],
      ∀ (Q : {e // p e} → Finset (Fin n)) (t : {e // p e} → ℝ),
      (∀ e, t e ∈ Icc s F.θ) → ∀ (G : {e // p e} → Pos → ℝ≥0∞), (∀ e, Measurable (G e)) →
      (∫⁻ ω, ∏ e : {e // p e}, G e ((F.dz s
        (shift Zh (freeze M (Q e) e (glue M ξ ω))) (M e).1 (M e).2 (t e)).1)
        ∂(Measure.pi (F.pairLaw s Zh M))) ≤
      ∏ e : {e // p e}, ENNReal.ofReal (K*(2/scRf N)^3) * ∫⁻ y, G e y := by
  classical
  obtain ⟨C₀,hC₀,N₁,hdens⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨N₂,hsc⟩ := probe_scales Cf 1 one_pos Bs
  have hψc : Continuous P.ψ := hP.ψ.smooth.continuous
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Pos) 1 |>.image hψc).bddAbove
  let K := (1+C₀)*(max 1 B)
  have hK : 0 < K := mul_pos (by linarith) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hψ (x : Pos) : P.ψ x ≤ max 1 B := by
    by_cases hx : ‖x‖ ≤ 1
    · exact (hB ⟨x,by simpa [Metric.mem_closedBall] using hx,rfl⟩).trans (le_max_right _ _)
    · rw [hP.ψ.support x (lt_of_not_ge hx)]
      exact zero_le_one.trans (le_max_left _ _)
  refine ⟨K,hK,max N₁ N₂,?_⟩
  intro F N s hN h Zh n M hM ξ p _ Q t ht G hG
  obtain ⟨hexp,hsmall,_,_⟩ := hsc N (le_trans (le_max_right _ _) hN) h.two
  obtain ⟨_,hp,hunit,hdev⟩ := hdens F N s (le_trans (le_max_left _ _) hN) h
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hR1 := (od_scRf_bounds (show 1 ≤ N from le_trans (by decide : 1 ≤ 2) h.two)).2
  have hfc : Continuous (F.E.f s) := od_slice_cont h.env.data ⟨by linarith [h.ok.start,h.mem.1,h.env.data.pad_pos],by linarith [h.ok.stop,h.mem.2,h.env.data.pad_pos]⟩
  let g := fun e : Fin n => fun x : Pos => ENNReal.ofReal (F.offDens N s (Zh (M e).1) x)
  let ν := fun e : Fin n => F.offLaw N s (Zh (M e).2)
  have hg (e : Fin n) : Measurable (g e) := by
    have hc : Continuous (fun x : Pos => F.P.ψ x * F.E.f s ((Zh (M e).1).1-scRf N • x,(Zh (M e).1).2) / F.hatDens N s (Zh (M e).1)) :=
      ((h.prof ▸ hψc).mul (od_shift_cont hfc (scRf N) (Zh (M e).1))).div_const _
    exact ENNReal.measurable_ofReal.comp hc.measurable
  have hgK (e : Fin n) (x : Pos) : g e x ≤ ENNReal.ofReal K := by
    apply ENNReal.ofReal_le_ofReal
    have hh := (abs_le.mp ((hdev (Zh (M e).1)).2.2.2 x)).2
    have h1 : C₀*scRf N*P.ψ x ≤ C₀ * P.ψ x := by
      calc
        _ ≤ C₀*1*P.ψ x := by gcongr; exact hP.ψ.nonneg x
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_left (hψ x) (show 0 ≤ 1+C₀ by linarith)
    change F.offDens N s (Zh (M e).1) x ≤ K
    unfold K
    linarith
  have hgU (e : Fin n) (x : Pos) (hx : 1 < ‖x‖) : g e x = 0 := by
    unfold g Pred.offDens
    rw [h.prof,hP.ψ.support x hx]
    simp
  have hgp : ∀ e, IsProbabilityMeasure (volume.withDensity (g e)) := fun e => hp _
  haveI : ∀ e, IsProbabilityMeasure (ν e) := fun e => hp _
  haveI : ∀ e, IsProbabilityMeasure (F.pairLaw s Zh M e) := fun e => by
    unfold Pred.pairLaw
    exact @MeasureTheory.Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ (hp _) (hp _)
  have hh := restore_fixed_time s Zh M hM ξ p Q t P Bs T pad Cf cf h hexp hsmall ht hR hτ
    g hg hgp ν (ENNReal.ofReal K) hgK hgU G hG
  refine hh.trans_eq ?_
  apply Finset.prod_congr rfl
  intro e _
  congr 1
  rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_pow (by positivity)]
  congr 2 <;> exact ENNReal.coe_nnreal_eq _

end ChaosF.S6
