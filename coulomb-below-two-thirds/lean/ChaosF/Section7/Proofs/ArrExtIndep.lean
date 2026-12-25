module

public import ChaosF.Section4.Proofs.TrpCen
public import ChaosF.Section7.Proofs.ArrProbeIndependent

/-! # Disjoint families conditioned on a fixed colour of sources -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

theorem arr_ext_indep {N n k : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (J : Finset (Fin N)) (E : Config N → Set (Fin (n+2) → Phase))
    (hmeas : MeasurableSet {p : Config N × (Fin (n+2) → Phase) | p.2 ∈ E p.1})
    (hJ : ∀ X Y : Config N, (∀ i ∈ J, X i = Y i) → E X = E Y)
    (M : Fin k → Fin (n+2) → Fin N) (hinj : Function.Injective (Function.uncurry M))
    (hdisj : ∀ e i, M e i ∉ J) :
    (Measure.pi fun _ : Fin N => μ) {Y | ∀ e, (fun i => Y (M e i)) ∈ E Y} ≤
      (⨆ X, (Measure.pi fun _ : Fin (n+2) => μ) (E X)) ^ k := by
  have hset : MeasurableSet {Y : Config N | ∀ e, (fun i => Y (M e i)) ∈ E Y} := by
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro e
    exact hmeas.preimage (measurable_id.prodMk
      (measurable_pi_iff.mpr fun i => measurable_pi_apply (M e i)))
  refine trp_fubini_le μ Jᶜ _ hset _ ?_
  intro Z
  have he : MeasurableSet (E Z) := hmeas.preimage (measurable_const.prodMk measurable_id)
  refine (measure_mono ?_).trans ((arr_coarse_family μ (E Z) he M hinj).le.trans
    (pow_le_pow_left (le_iSup (fun X => (Measure.pi fun _ : Fin (n+2) => μ) (E X)) Z) k))
  intro w hw e
  have heq : E Z = E (Jᶜ.piecewise w Z) := hJ _ _ (fun i hi =>
    (Finset.piecewise_eq_of_notMem _ _ _ (by simpa using hi : i ∉ Jᶜ)).symm)
  have hvec : (fun i => w (M e i)) = (fun i => Jᶜ.piecewise w Z (M e i)) := by
    funext i
    exact (Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_compl.mpr (hdisj e i))).symm
  rw [heq,hvec]
  exact hw e

end ChaosF.Proofs
