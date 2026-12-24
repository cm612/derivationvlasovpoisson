module
public import ChaosF.Section6.Proofs.RestoreFixedTimeLaw
public import ChaosF.Section6.Proofs.FrozenProbe
public import ChaosF.Section6.Proofs.ProbeEvent

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

theorem restore_one_density (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (n : ℕ) (M : Fin n → Fin N × Fin N),
      IsMatching M → ∀ (e : Fin n), IsProbabilityMeasure (F.pairLaw s Zh M e) →
      ∀ (ξ : Fin N → Pos) (Q : Finset (Fin n))
      (ω : Fin n → Pos × Pos) (t : ℝ), t ∈ Icc s F.θ →
      ∀ G : Pos → ℝ≥0∞, Measurable G →
      (∫⁻ x, G ((F.dz s (frozenArray Zh M ξ Q ω e x) (M e).1 (M e).2 t).1)
        ∂(F.pairLaw s Zh M e)) ≤ ENNReal.ofReal (K*(2/scRf N)^3)*∫⁻ y, G y := by
  classical
  obtain ⟨K,hK,N₀,h⟩ := restore_fixed_time_law P hP Bs T pad Cf cf
  refine ⟨K,hK,N₀,?_⟩
  intro F N s hN hF Zh n M hM e hμ ξ Q ω t ht G hG
  let M₁ : Fin 1 → Fin N × Fin N := fun _ => M e
  let ξ₀ := freeze M Q e (glue M ξ ω)
  let μ := F.pairLaw s Zh M e
  letI : IsProbabilityMeasure μ := hμ
  let p : Fin 1 → Prop := fun _ => True
  letI : DecidablePred p := fun _ => isTrue trivial
  let e₀ : {z // p z} := ⟨0,trivial⟩
  letI : Unique {z // p z} := ⟨⟨e₀⟩,fun z => Subtype.ext (Subsingleton.elim z.1 e₀.1)⟩
  have hh := h F N s hN hF Zh 1 M₁ (isMatching_singleton M hM e) ξ₀ p
    (fun _ => ∅) (fun _ => t) (fun _ => ht) (fun _ => G) (fun _ => hG)
  let V (x : Pos × Pos) := G ((F.dz s (frozenArray Zh M ξ Q ω e x) (M e).1 (M e).2 t).1)
  have hD : Measurable (fun x : Pos × Pos =>
      (F.dz s (frozenArray Zh M ξ Q ω e x) (M e).1 (M e).2 t).1) := by
    have hh := (probe_dz_meas s P Bs T pad Cf cf hF (M e).1 (M e).2).comp
      ((frozen_array_measurable Zh M ξ Q ω e).prodMk (measurable_const (a := t)))
    have he : (fun x : Pos × Pos => (F.dz s (frozenArray Zh M ξ Q ω e x) (M e).1 (M e).2 t).1) =
        (fun x => (xvPred (F:=F) s (M e).1 (M e).2 (frozenArray Zh M ξ Q ω e x,t) -
          xvPred (F:=F) s (M e).2 (M e).1 (frozenArray Zh M ξ Q ω e x,t)).1) := by
      funext x
      unfold Pred.dz
      rw [xv_pred_eq s _ _ (frozenArray Zh M ξ Q ω e x,t) P Bs T pad Cf cf hF ht,
        xv_pred_eq s _ _ (frozenArray Zh M ξ Q ω e x,t) P Bs T pad Cf cf hF ht]
    rw [he]
    exact hh
  have hVm : Measurable V := hG.comp hD
  have hInt : (∫⁻ w₁ : Fin 1 → Pos × Pos, V (w₁ 0) ∂(Measure.pi fun _ : Fin 1 => μ)) ≤
      ENNReal.ofReal (K*(2/scRf N)^3)*∫⁻ y, G y := by
    simp only [Fintype.prod_unique] at hh
    refine (le_of_eq ?_).trans hh
    apply lintegral_congr
    intro w₁
    have hω : (fun _ : Fin 1 => w₁ 0) = w₁ := by
      funext z
      rw [Subsingleton.elim z (0:Fin 1)]
    have hzEq : frozenArray Zh M ξ Q ω e (w₁ 0) = shift Zh (glue M₁ ξ₀ w₁) := by
      unfold frozenArray
      rw [frozen_as_singleton M hM,hω]
    have hfreeze (j : Fin 1) (u : Fin N → Pos) : freeze M₁ ∅ j u = u := by
      funext l
      simp [freeze]
    simp only [V,hzEq,hfreeze,M₁]
  have heval := measurePreserving_eval (fun _ : Fin 1 => μ) (0:Fin 1)
  rwa [heval.lintegral_comp hVm] at hInt

end ChaosF.S6
