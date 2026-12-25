module
public import RepulsiveChaos.Stress.Rest.Removable.Pieces
public import RepulsiveChaos.Stress.Rest.Removable.GatedPair
public import RepulsiveChaos.Stress.Rest.Removable.TransitionGateFTC
public import RepulsiveChaos.Stress.Rest.Growing.TransitionPair

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal
open StressChord

/-- Each individual bump is a score, as a singleton sub-sum. -/
theorem packed_score_single {m : ℕ} {p : StressParams} {Tn : ℝ} {c : Fin m → Phase}
    {β : Fin m → Phase → ℝ} {A Jc : ℝ} (hP : Packed p Tn c β A Jc)
    (α : Fin m) : StressScore p A (bumpIn Tn (c α) (β α)) := by
  simpa only [subSum_singleton] using hP.2.1 {α}

theorem scalarK_gated_eq_alive {n m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ)
    (β : Fin m → Phase → ℝ) (a : StressPaths n) (t : ℝ) (i j : Fin n) :
    scalarK (gatedSum Tn c ρ β) a t i j =
      scalarK (subSum Tn c β (aliveAt ρ t)) a t i j := by
  unfold scalarK hessNN
  simp only [(gated_slice Tn c ρ β t).2]

theorem scalarK_gated_indicator {n m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ)
    (β : Fin m → Phase → ℝ) (hβ : ∀ α, ContDiff ℝ 3 (β α)) (a : StressPaths n)
    (t : ℝ) (i j : Fin n) :
    scalarK (gatedSum Tn c ρ β) a t i j = ∑ α,(Iio (ρ α)).indicator
      (fun s => scalarK (bumpIn Tn (c α) (β α)) a s i j) t := by
  rw [scalarK_gated_eq_alive,scalarK_subSum Tn c β hβ]
  exact sum_alive_indicator ρ (fun α s => scalarK (bumpIn Tn (c α) (β α)) a s i j) t

theorem gated_scalar_cap {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    {Tn : ℝ} {c : Fin m → Phase} {β : Fin m → Phase → ℝ} {A Jc : ℝ}
    (hP : Packed p Tn c β A Jc) (ρ : Fin m → ℝ) {t : ℝ} (ht : t ∈ Icc 0 p.T) (i j : Fin n) :
    |scalarK (gatedSum Tn c ρ β) a t i j| ≤ A := by
  rw [scalarK_gated_eq_alive]
  exact scalarK_abs_le ha.valid.2.2.1 (hP.2.1 _) a ht i j

/-- A globally measurable extension, varying only on the physical interval.
The trajectories themselves need not be regular outside that interval. -/
theorem gated_scalar_clamp_measurable {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    {Tn : ℝ} {c : Fin m → Phase} {β : Fin m → Phase → ℝ} {A Jc : ℝ}
    (hP : Packed p Tn c β A Jc) (ρ : Fin m → ℝ) {i j : Fin n} (hij : i ≠ j) :
    Measurable (fun t => scalarK (gatedSum Tn c ρ β) a (restClamp p.T t) i j) := by
  simp_rw [scalarK_gated_indicator Tn c ρ β hP.1]
  apply Finset.measurable_sum
  intro α _
  let I := fun t => scalarK (bumpIn Tn (c α) (β α)) a t i j
  have hI : ContinuousOn I (Icc 0 p.T) := scalarK_continuousOn a ha _ (packed_score_single hP α) hij
  have hI' : Continuous (fun t => I (restClamp p.T t)) :=
    hI.comp_continuous (restClamp_cont _) (restClamp_mem ha.valid.2.2.1)
  have hset : MeasurableSet {t : ℝ | restClamp p.T t < ρ α} :=
    measurableSet_lt (restClamp_cont _).measurable measurable_const
  have he : (fun t => (Iio (ρ α)).indicator I (restClamp p.T t)) =
      {t : ℝ | restClamp p.T t < ρ α}.indicator (fun t => I (restClamp p.T t)) := by
    funext t
    simp [Set.indicator_apply]
  rw [he]
  exact hI'.measurable.indicator hset

/-- Shallow excursion with removals. The actual scalar jumps appear exactly;
the regular derivative is evaluated for the alive sub-sum, hence the
common density is charged only once. -/
theorem gated_scalar_shallow_variation {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    {Tn : ℝ} {c : Fin m → Phase} {β : Fin m → Phase → ℝ} {A Jc : ℝ}
    (hP : Packed p Tn c β A Jc) (ρ : Fin m → ℝ)
    {Cψ : ℝ} (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) {i j : Fin n} (hij : i ≠ j)
    {r : ℝ} (hr : r ∈ Icc (1/2:ℝ) 1) {e : ℝ × ℝ}
    (he : CompleteExcursion (fun t => relR a t i j) p.T r e)
    (hn : ¬DeepExcursion (fun t => relR a t i j) p.T r e) :
    |scalarK (gatedSum Tn c ρ β) a e.2 i j-scalarK (gatedSum Tn c ρ β) a e.1 i j| ≤
      (∫ t in Ioo e.1 e.2,growingTransitionDensity p a A Cψ i j t) +
        ∑ α, if e.1 < ρ α ∧ ρ α ≤ e.2 then
          |scalarK (bumpIn Tn (c α) (β α)) a (ρ α) i j| else 0 := by
  let f := fun α t => scalarK (bumpIn Tn (c α) (β α)) a t i j
  let d := fun α t => scalarKDeriv p (bumpIn Tn (c α) (β α)) a t i j
  let D := growingTransitionDensity p a A Cψ i j
  have ht : Ioo e.1 e.2 ⊆ Icc 0 p.T := Ioo_subset_Icc_self.trans
    (Icc_subset_Icc he.1 he.2.2.1)
  have hac (α : Fin m) := scalarK_ac_deriv a ha _ (packed_score_single hP α) i j hij
  have hFTC (α : Fin m) := ac_ftc_subinterval ha.valid.2.2.1 (hac α).1 (hac α).2
  have hd (α : Fin m) : IntegrableOn (d α) (Ioo e.1 e.2) := (hFTC α).1.mono_set ht
  have hftc (α : Fin m) (s : ℝ) (hs : s ∈ Icc e.1 e.2) :
      f α s-f α e.1 = ∫ t in Icc e.1 s,d α t :=
    (hFTC α).2 _ _ he.1 hs.1 (hs.2.trans he.2.2.1)
  have hD : IntegrableOn D (Ioo e.1 e.2) :=
    (growingTransitionDensity_integrable a ha A Cψ hij).mono_set ht
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo e.1 e.2), |∑ α,(Iio (ρ α)).indicator (d α) t| ≤ D t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t hmem
    have hh := scalarKDeriv_shallow_le a ha (hP.2.1 (aliveAt ρ t)) hCψ (ht hmem) hij
      (shallow_band hr he hn hmem)
    rw [scalarKDeriv_subSum p Tn c β hP.1] at hh
    rw [sum_alive_indicator ρ (fun α s => scalarKDeriv p (bumpIn Tn (c α) (β α)) a s i j) t] at hh
    exact hh
  rw [scalarK_gated_indicator Tn c ρ β hP.1,scalarK_gated_indicator Tn c ρ β hP.1]
  exact gated_sum_variation_le he.2.1.le ρ f d hd hftc D hD hbound

end RepulsiveChaos.StressRest
