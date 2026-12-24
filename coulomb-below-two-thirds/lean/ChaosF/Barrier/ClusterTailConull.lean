module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs

/-! # Section 13, B5 (cluster tail): the product launch law has a density, so good data is conull.

`ct_pi_withDensity`: the product of the launch law `launchLaw g` is the density `∏ ofReal (g (Z i))` with respect to
`volume` on `Config N` (proof of `CoulombCutoff.initialLaw_eq_withDensity`, copied).  `ct_pi_null`: a `volume`-null set
is `launchLaw`-product null.  `ct_tail_good`: an event of the product law keeps its mass after intersecting with a set whose
complement is `volume`-null (e.g. `goodInitial`).  Helpers prefixed `ct_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- Fubini for a finite product of measures with product integrand (copied from `CoulombCutoff`). -/
theorem ct_lintegral_fin_prod_pi {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → E i → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n n_ih =>
      calc
        _ = ∫⁻ x : E 0 × ((i : Fin n) → E (Fin.succ i)),
            f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)
            ∂((μ 0).prod (Measure.pi (fun i ↦ μ i.succ))) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp']
          · simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
              Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
              Fin.zero_succAbove, cast_eq, Fin.cons_zero]
          · exact (Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)).aemeasurable
        _ = (∫⁻ x, f 0 x ∂μ 0)
            * ∏ i : Fin n, ∫⁻ (x : E (Fin.succ i)), f (Fin.succ i) x ∂(μ i.succ) := by
          rw [← n_ih (fun i => f i.succ) (fun i => hf _), ← lintegral_prod_mul]
          · exact (hf 0).aemeasurable
          · exact (Finset.measurable_prod _ fun i _ => (hf _).comp (measurable_pi_apply i)).aemeasurable
        _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by rw [Fin.prod_univ_succ]

/-- The product of the launch laws has density `∏ ofReal (g (Z i))` with respect to `volume`. -/
theorem ct_pi_withDensity {N : ℕ} {g : Phase → ℝ} (hg : LaunchDensity g) :
    Measure.pi (fun _ : Fin N => launchLaw g) =
      (volume : Measure (Config N)).withDensity (fun Z => ∏ i, ENNReal.ofReal (g (Z i))) := by
  have hmeas : Measurable g := hg.cont.measurable
  have hf : Measurable (fun z => ENNReal.ofReal (g z)) := ENNReal.measurable_ofReal.comp hmeas
  haveI : IsFiniteMeasure (launchLaw g) := by
    unfold launchLaw
    exact isFiniteMeasure_withDensity_ofReal hg.integrable.2
  refine Measure.pi_eq fun s hs => ?_
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hgm : Measurable (fun Z : Config N => ∏ i, ENNReal.ofReal (g (Z i))) :=
    Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox]
  have hind : (Set.univ.pi s).indicator (fun Z : Config N => ∏ i, ENNReal.ofReal (g (Z i))) =
      fun Z => ∏ i, (s i).indicator (fun z => ENNReal.ofReal (g z)) (Z i) := by
    funext Z
    by_cases hZ : Z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hZ]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (Set.mem_univ_pi.1 hZ i)]
    · rw [Set.indicator_of_notMem hZ]
      obtain ⟨i, hi⟩ : ∃ i, Z i ∉ s i := by
        by_contra hcon
        push Not at hcon
        exact hZ (Set.mem_univ_pi.2 hcon)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  have hvol : (volume : Measure (Config N)) = Measure.pi (fun _ : Fin N => (volume : Measure Phase)) :=
    rfl
  rw [hind, hvol, ct_lintegral_fin_prod_pi (μ := fun _ : Fin N => (volume : Measure Phase))
    (fun _ => (s _).indicator (fun z => ENNReal.ofReal (g z)))
    (fun i => hf.indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i)]
  show _ = (launchLaw g) (s i)
  unfold launchLaw
  rw [withDensity_apply _ (hs i)]

/-- A `volume`-null set is null for the product launch law. -/
theorem ct_pi_null {N : ℕ} {g : Phase → ℝ} (hg : LaunchDensity g) {S : Set (Config N)}
    (hS : (volume : Measure (Config N)) S = 0) :
    (Measure.pi (fun _ : Fin N => launchLaw g)) S = 0 := by
  rw [ct_pi_withDensity hg]
  exact withDensity_absolutelyContinuous _ _ hS

/-- Intersecting an event of the product law with a set whose complement is `volume`-null keeps its mass. -/
theorem ct_tail_good {N : ℕ} {g : Phase → ℝ} (hg : LaunchDensity g) {E G : Set (Config N)} {b : ℝ}
    (hG : (volume : Measure (Config N)) Gᶜ = 0)
    (hE : ENNReal.ofReal b ≤ (Measure.pi (fun _ : Fin N => launchLaw g)) E) :
    ENNReal.ofReal b ≤ (Measure.pi (fun _ : Fin N => launchLaw g)) (E ∩ G) := by
  have hn : (Measure.pi (fun _ : Fin N => launchLaw g)) Gᶜ = 0 := ct_pi_null hg hG
  rw [measure_inter_conull hn]
  exact hE

end ChaosF.BarrierProofs
