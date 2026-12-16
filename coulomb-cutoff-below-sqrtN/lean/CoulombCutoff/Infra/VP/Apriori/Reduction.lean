module

public import CoulombCutoff.Infra.VP.Apriori.Frame
public import CoulombCutoff.Infra.VP.Characteristics
public import CoulombCutoff.Infra.Flow.Liouville
public import CoulombCutoff.Infra.Flow.TimeDependent

/-!
# A priori bound (A.I5.1): from classical solutions to the Lagrangian frame

Part of the decomposition of A.I5.1 (the a priori bound; route and plan in
`harness/notes/A.I5.1.md`, statement layer in `Infra/VP/AprioriBound.lean`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology Metric

/-! ### Step 5: from classical solutions to the Lagrangian frame -/


section TimeDep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint continuity of a time-dependent flow of a uniformly Lipschitz field. -/
theorem IsTimeDepFlow.continuous_joint {K : NNReal} {F : ℝ → E → E} (hF : ∀ t, LipschitzWith K (F t))
    {ψ : ℝ → ℝ → E → E} (h : IsTimeDepFlow F ψ) :
    Continuous (fun p : ℝ × ℝ × E => ψ p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨r₀, t₀, z₀⟩
  have hct : ∀ t z, Continuous fun r => ψ r t z := fun t z =>
    continuous_iff_continuousAt.2 fun r => (h.deriv t z r).continuousAt
  have hg : Continuous fun p : ℝ × ℝ × E =>
      (dist p.2.2 z₀ + dist (ψ p.2.1 t₀ z₀) z₀) * Real.exp (K * |p.1 - p.2.1|) +
        dist (ψ p.1 t₀ z₀) (ψ r₀ t₀ z₀) := by
    have h1 := hct t₀ z₀
    fun_prop
  have hg0 : Tendsto (fun p : ℝ × ℝ × E =>
      (dist p.2.2 z₀ + dist (ψ p.2.1 t₀ z₀) z₀) * Real.exp (K * |p.1 - p.2.1|) +
        dist (ψ p.1 t₀ z₀) (ψ r₀ t₀ z₀)) (nhds (r₀, t₀, z₀)) (nhds 0) := by
    have := hg.continuousAt (x := (r₀, t₀, z₀)).tendsto
    simpa [h.self] using this
  rw [ContinuousAt]
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
    (Filter.Eventually.of_forall fun p => ?_) hg0)
  obtain ⟨r, t, z⟩ := p
  have h1 := timedep_dist_le hF (f := fun r => ψ r t z) (g := fun r => ψ r t₀ z₀)
    (fun s => h.deriv t z s) (fun s => h.deriv t₀ z₀ s) t r
  simp only [h.self] at h1
  have h2 := dist_triangle (ψ r t z) (ψ r t₀ z₀) (ψ r₀ t₀ z₀)
  have h3 : dist z (ψ t t₀ z₀) ≤ dist z z₀ + dist (ψ t t₀ z₀) z₀ := by
    have := dist_triangle z z₀ (ψ t t₀ z₀)
    rw [dist_comm z₀] at this; exact this
  have h4 : 0 ≤ Real.exp (K * |r - t|) := (Real.exp_pos _).le
  simp only
  nlinarith [mul_le_mul_of_nonneg_right h3 h4]
end TimeDep

section Trunc

/-- Field truncated in `x` by a radial retraction onto the ball of radius `max 1 R`. -/
noncomputable def truncG (G : ℝ → Pos → Pos) (R : ℝ) (s : ℝ) (x : Pos) : Pos :=
  G s (radialRetraction (max 1 R) x)

/-- The truncated field agrees with `G` inside the ball. -/
theorem truncG_eq {G : ℝ → Pos → Pos} {R : ℝ} (hR : 1 ≤ R) {x : Pos} (hx : ‖x‖ ≤ R) (s : ℝ) :
    truncG G R s x = G s x := by
  have h0 : 0 < max 1 R := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [truncG, radialRetraction_of_norm_le h0 (by rwa [max_eq_right hR])]

/-- The truncated field is jointly continuous. -/
theorem truncG_continuous {G : ℝ → Pos → Pos} (hGc : Continuous (fun p : ℝ × Pos => G p.1 p.2))
    (R : ℝ) : Continuous (fun p : ℝ × Pos => truncG G R p.1 p.2) := by
  have h0 : 0 < max 1 R := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact hGc.comp (continuous_fst.prodMk
    ((lipschitzWith_radialRetraction (E := Pos) h0).continuous.comp continuous_snd))

/-- The truncated field is globally Lipschitz in `x`, uniformly in time. -/
theorem truncG_lipschitz {G : ℝ → Pos → Pos}
    (hGL : ∀ R : ℝ, ∃ L : NNReal, ∀ s, LipschitzOnWith L (G s) (Metric.closedBall 0 R)) (R : ℝ) :
    ∃ K : NNReal, ∀ s, LipschitzWith K (truncG G R s) := by
  have hR : 0 < max 1 R := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨L, hL⟩ := hGL (max 1 R)
  refine ⟨L * 2, fun s => ?_⟩
  have h := (hL s).comp (lipschitzWith_radialRetraction (E := Pos) hR).lipschitzOnWith
    (s := univ) (fun x _ => by simpa using norm_radialRetraction_le hR x)
  exact lipschitzOnWith_univ.1 h

/-- Lipschitz and continuity properties of the truncated characteristic field. -/
theorem trunc_vlasov_props {G : ℝ → Pos → Pos} (hGc : Continuous (fun p : ℝ × Pos => G p.1 p.2))
    (hGL : ∀ R : ℝ, ∃ L : NNReal, ∀ s, LipschitzOnWith L (G s) (Metric.closedBall 0 R)) (R : ℝ) :
    ∃ K : NNReal, (∀ t, LipschitzWith K (truncG G R t)) ∧
      (∀ t, LipschitzWith (max 1 K) (vlasovField (truncG G R) t)) ∧
      Continuous (Function.uncurry (vlasovField (truncG G R))) := by
  obtain ⟨K, hK⟩ := truncG_lipschitz hGL R
  have hcont := truncG_continuous hGc R
  refine ⟨K, hK, lipschitzWith_vlasovField hK, ?_⟩
  have : Continuous fun p : ℝ × Phase => truncG G R p.1 p.2.1 :=
    hcont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  exact (continuous_snd.comp continuous_snd).prodMk this

/-- A measure-preserving flow of the truncated characteristic field (Liouville). -/
theorem exists_trunc_flow {G : ℝ → Pos → Pos} (hGc : Continuous (fun p : ℝ × Pos => G p.1 p.2))
    (hGL : ∀ R : ℝ, ∃ L : NNReal, ∀ s, LipschitzOnWith L (G s) (Metric.closedBall 0 R)) (R : ℝ) :
    ∃ ψ : ℝ → ℝ → Phase → Phase, IsTimeDepFlow (vlasovField (truncG G R)) ψ ∧
      ∀ s t, MeasurePreserving (ψ s t) volume volume := by
  obtain ⟨K, hK⟩ := truncG_lipschitz hGL R
  have hcont := truncG_continuous hGc R
  have hFL : ∀ t, LipschitzWith (max 1 K) (vlasovField (truncG G R) t) :=
    lipschitzWith_vlasovField hK
  have hFc : Continuous (Function.uncurry (vlasovField (truncG G R))) := by
    have : Continuous fun p : ℝ × Phase => truncG G R p.1 p.2.1 :=
      hcont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact (continuous_snd.comp continuous_snd).prodMk this
  obtain ⟨ψ, hψ⟩ := exists_flow_of_lipschitz_timedep hFc hFL
  exact ⟨ψ, hψ, fun s t => vlasovFlow_measurePreserving hcont hK hψ s t⟩

/-- `vlasovRadius` is monotone in `T` and `ρ`. -/
theorem vlasovRadius_mono {T₀ T C ρ₀ ρ : ℝ} (hT₀ : 0 ≤ T₀) (hC : 0 ≤ C) (hρ₀ : 0 ≤ ρ₀)
    (hT : T₀ ≤ T) (hρ : ρ₀ ≤ ρ) : vlasovRadius T₀ C ρ₀ ≤ vlasovRadius T C ρ := by
  unfold vlasovRadius
  have hT0 : 0 ≤ T := hT₀.trans hT
  have h1 : ρ₀ + 2 * T₀ * C ≤ ρ + 2 * T * C := by nlinarith
  have h2 : 0 ≤ ρ₀ + 2 * T₀ * C := by positivity
  have h3 : T₀ * (ρ₀ + 2 * T₀ * C) ≤ T * (ρ + 2 * T * C) :=
    mul_le_mul hT h1 h2 hT0
  nlinarith

end Trunc


/-- Global flow of a bounded, continuous field, locally Lipschitz in `x` uniformly in time, with
Liouville (M-H). Hint: existence/uniqueness/group law/continuity as in `Characteristics.lean`
(`exists_truncated_solution`, `exists_vlasov_solution`, `vlasov_solutions_eq_Icc`, with
`selfField ω f` replaced by `G`); Liouville by truncation: `G_n(s,x) = G(s, radialRetraction R_n x)`
is globally Lipschitz, `vlasovFlow_measurePreserving` gives a measure-preserving flow `ψ_n`, and
`φ s t = ψ_n s t` on `φ_{s,t}⁻¹(closedBall 0 n)` for `|s|, |t| ≤ n` (`norm_le_vlasovRadius`,
uniqueness); so `vol(φ⁻¹(A ∩ B_n)) = vol(A ∩ B_n)`, then `n → ∞` (`measure_iUnion_eq_iSup`). -/
theorem exists_flow_of_bounded_lipschitzOnBall {G : ℝ → Pos → Pos}
    (hGc : Continuous (fun p : ℝ × Pos => G p.1 p.2)) (hGb : ∃ C : ℝ, ∀ s x, ‖G s x‖ ≤ C)
    (hGL : ∀ R : ℝ, ∃ L : NNReal, ∀ s, LipschitzOnWith L (G s) (Metric.closedBall 0 R)) :
    ∃ φ : ℝ → ℝ → Phase → Phase, (∀ t z, φ t t z = z) ∧
      (∀ t z s, HasDerivAt (fun r => φ r t z) ((φ s t z).2, G s (φ s t z).1) s) ∧
      (∀ s t r z, φ s t (φ t r z) = φ s r z) ∧
      Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) ∧
      ∀ s t, MeasurePreserving (φ s t) volume volume := by
  obtain ⟨C₁, hC₁⟩ := hGb
  set C : ℝ := max C₁ 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC : ∀ s x, ‖G s x‖ ≤ C := fun s x => (hC₁ s x).trans (le_max_left _ _)
  choose ψ hψ hψmp using fun R => exists_trunc_flow hGc hGL R
  set Rad : ℝ → ℝ → ℝ := fun T ρ => max 1 (vlasovRadius T C ρ) with hRad
  have hRad1 : ∀ T ρ, 1 ≤ Rad T ρ := fun T ρ => le_max_left _ _
  have hRadQ : ∀ T ρ, vlasovRadius T C ρ ≤ Rad T ρ := fun T ρ => le_max_right _ _
  -- a priori bound along truncated characteristics
  have hA : ∀ (R : ℝ) (t : ℝ) (z : Phase) {T ρ s₁ s₂ : ℝ}, 0 ≤ T → s₁ ∈ Icc (-T) T →
      s₂ ∈ Icc (-T) T → ‖ψ R s₁ t z‖ ≤ ρ → ‖ψ R s₂ t z‖ ≤ vlasovRadius T C ρ := by
    intro R t z T ρ s₁ s₂ hT hs₁ hs₂ h
    exact norm_le_vlasovRadius (γ := fun r => ψ R r t z)
      (g := fun r => truncG G R r (ψ R r t z).1) hT hC0 (fun r _ => (hψ R).deriv t z r)
      (fun r _ => hC _ _) hs₁ hs₂ h
  -- stabilisation
  have hB : ∀ {T ρ R R' t r : ℝ} {z : Phase}, 0 ≤ T → Rad T ρ ≤ R → Rad T ρ ≤ R' →
      t ∈ Icc (-T) T → ‖z‖ ≤ ρ → r ∈ Icc (-T) T → ψ R r t z = ψ R' r t z := by
    intro T ρ R R' t r z hT hR hR' ht hz hr
    obtain ⟨L, hL⟩ := hGL (vlasovRadius T C ρ)
    have hsol : ∀ R'', Rad T ρ ≤ R'' → ∀ r ∈ Icc (-T) T,
        HasDerivAt (fun r => ψ R'' r t z) (vlasovField G r (ψ R'' r t z)) r ∧
          ψ R'' r t z ∈ closedBall (0 : Phase) (vlasovRadius T C ρ) := by
      intro R'' hR'' r hr
      have hb : ‖ψ R'' r t z‖ ≤ vlasovRadius T C ρ :=
        hA R'' t z hT ht hr (by rw [(hψ R'').self]; exact hz)
      refine ⟨?_, by simpa using hb⟩
      have := (hψ R'').deriv t z r
      have h1 : truncG G R'' r (ψ R'' r t z).1 = G r (ψ R'' r t z).1 :=
        truncG_eq ((hRad1 T ρ).trans hR'') ((norm_fst_le _).trans (hb.trans ((hRadQ T ρ).trans hR''))) r
      simpa [vlasovField, h1] using this
    have key := dist_le_of_solutions_Icc (F := vlasovField G)
      (S := closedBall (0 : Phase) (vlasovRadius T C ρ)) (K := max 1 L) (c := -T) (d := T)
      (fun r _ => lipschitzOnWith_vlasovField (hL r))
      (f := fun r => ψ R r t z) (g := fun r => ψ R' r t z)
      (fun r hr => (hsol R hR r hr).1) (fun r hr => (hsol R hR r hr).2)
      (fun r hr => (hsol R' hR' r hr).1) (fun r hr => (hsol R' hR' r hr).2) ht hr
    simp only [(hψ R).self, (hψ R').self, dist_self, zero_mul] at key
    exact dist_le_zero.1 key
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ → Phase → Phase,
      φ = fun r t z => ψ (Rad (max |r| |t|) ‖z‖) r t z := ⟨_, rfl⟩
  have hC' : ∀ {T ρ R r t : ℝ} {z : Phase}, |r| ≤ T → |t| ≤ T → ‖z‖ ≤ ρ → Rad T ρ ≤ R →
      φ r t z = ψ R r t z := by
    intro T ρ R r t z hr ht hz hR
    rw [hφ]
    have hT₀ : max |r| |t| ≤ T := max_le hr ht
    have hm0 : 0 ≤ max |r| |t| := le_max_of_le_left (abs_nonneg _)
    have hmono : Rad (max |r| |t|) ‖z‖ ≤ Rad T ρ :=
      max_le_max le_rfl (vlasovRadius_mono hm0 hC0 (norm_nonneg _) hT₀ hz)
    exact hB (T := max |r| |t|) (ρ := ‖z‖) hm0 le_rfl (hmono.trans hR)
      (abs_le.1 (le_max_right _ _)) le_rfl (abs_le.1 (le_max_left _ _))
  have hself : ∀ t z, φ t t z = z := fun t z => by rw [hφ]; exact (hψ _).self t z
  have hderiv : ∀ t z s, HasDerivAt (fun r => φ r t z) ((φ s t z).2, G s (φ s t z).1) s := by
    intro t z s
    set T : ℝ := |s| + |t| + 1 with hT
    set R : ℝ := Rad T ‖z‖ with hR
    have hT0 : 0 ≤ T := by positivity
    have hsT : |s| ≤ T := by linarith [abs_nonneg t]
    have htT : |t| ≤ T := by linarith [abs_nonneg s]
    have hev : (fun r => φ r t z) =ᶠ[nhds s] fun r => ψ R r t z := by
      have : ∀ᶠ r in nhds s, |r| < |s| + 1 :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds (show |s| < |s| + 1 by linarith)
      filter_upwards [this] with r hr
      exact hC' (by linarith [abs_nonneg t]) htT le_rfl le_rfl
    have hb : ‖ψ R s t z‖ ≤ vlasovRadius T C ‖z‖ :=
      hA R t z hT0 (abs_le.1 htT) (abs_le.1 hsT) (by rw [(hψ R).self])
    have hd := (hψ R).deriv t z s
    have h1 : truncG G R s (ψ R s t z).1 = G s (ψ R s t z).1 :=
      truncG_eq (hRad1 T ‖z‖) ((norm_fst_le _).trans (hb.trans (hRadQ T ‖z‖))) s
    have hs : φ s t z = ψ R s t z := hC' hsT htT le_rfl le_rfl
    rw [hs]
    exact (hd.congr_deriv (by simp [vlasovField, h1])).congr_of_eventuallyEq hev
  have hcomp : ∀ s t r z, φ s t (φ t r z) = φ s r z := by
    intro s t r z
    set T : ℝ := |s| + |t| + |r| with hT
    set ρ : ℝ := ‖z‖ with hρ
    set Q : ℝ := vlasovRadius T C ρ with hQ
    set R : ℝ := max (Rad T ρ) (Rad T Q) with hR
    have hsT : |s| ≤ T := by linarith [abs_nonneg t, abs_nonneg r]
    have htT : |t| ≤ T := by linarith [abs_nonneg s, abs_nonneg r]
    have hrT : |r| ≤ T := by linarith [abs_nonneg t, abs_nonneg s]
    have hT0 : 0 ≤ T := by positivity
    have h1 : φ t r z = ψ R t r z := hC' htT hrT le_rfl (le_max_left _ _)
    have h2 : φ s r z = ψ R s r z := hC' hsT hrT le_rfl (le_max_left _ _)
    have hb : ‖ψ R t r z‖ ≤ Q :=
      hA R r z hT0 (abs_le.1 hrT) (abs_le.1 htT) (by rw [(hψ R).self])
    have h3 : φ s t (ψ R t r z) = ψ R s t (ψ R t r z) := hC' hsT htT hb (le_max_right _ _)
    obtain ⟨K, -, hFL, hFc⟩ := trunc_vlasov_props hGc hGL R
    rw [h1, h2, h3]
    exact (timedepFlow_comp hFc hFL (hψ R) s t r z).symm
  have hcont : Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨r₀, t₀, z₀⟩
    set T : ℝ := |r₀| + |t₀| + 1 with hT
    set ρ : ℝ := ‖z₀‖ + 1 with hρ
    set R : ℝ := Rad T ρ with hR
    obtain ⟨K, -, hFL, hFc⟩ := trunc_vlasov_props hGc hGL R
    have hψc := (hψ R).continuous_joint hFL
    have h1 : ∀ᶠ p : ℝ × ℝ × Phase in nhds (r₀, t₀, z₀), |p.1| < T := by
      have : IsOpen {p : ℝ × ℝ × Phase | |p.1| < T} := isOpen_lt (by fun_prop) continuous_const
      exact this.mem_nhds (by simp only [mem_ofPred_eq]; linarith [abs_nonneg t₀])
    have h2 : ∀ᶠ p : ℝ × ℝ × Phase in nhds (r₀, t₀, z₀), |p.2.1| < T := by
      have : IsOpen {p : ℝ × ℝ × Phase | |p.2.1| < T} := isOpen_lt (by fun_prop) continuous_const
      exact this.mem_nhds (by simp only [mem_ofPred_eq]; linarith [abs_nonneg r₀])
    have h3 : ∀ᶠ p : ℝ × ℝ × Phase in nhds (r₀, t₀, z₀), ‖p.2.2‖ < ρ := by
      have : IsOpen {p : ℝ × ℝ × Phase | ‖p.2.2‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
      exact this.mem_nhds (by simp only [mem_ofPred_eq]; linarith)
    have hev : (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) =ᶠ[nhds (r₀, t₀, z₀)]
        fun p => ψ R p.1 p.2.1 p.2.2 := by
      filter_upwards [h1, h2, h3] with p a b c
      exact hC' a.le b.le c.le le_rfl
    exact (hψc.continuousAt).congr hev.symm
  refine ⟨φ, hself, hderiv, hcomp, hcont, fun s t => ?_⟩
  have hcφ : Continuous (φ s t) := hcont.comp (by fun_prop : Continuous fun z : Phase => (s, t, z))
  refine ⟨hcφ.measurable, ?_⟩
  ext A hAm
  rw [Measure.map_apply hcφ.measurable hAm]
  set T : ℝ := |s| + |t| with hT
  have hsT : |s| ≤ T := by linarith [abs_nonneg t]
  have htT : |t| ≤ T := by linarith [abs_nonneg s]
  have hT0 : 0 ≤ T := by positivity
  have hset : ∀ n : ℕ, volume (φ s t ⁻¹' (A ∩ closedBall (0 : Phase) n)) =
      volume (A ∩ closedBall (0 : Phase) n) := by
    intro n
    set Q : ℝ := vlasovRadius T C n with hQ
    set R : ℝ := Rad T Q with hR
    have hAn : MeasurableSet (A ∩ closedBall (0 : Phase) n) := hAm.inter measurableSet_closedBall
    have hφeq : ∀ z : Phase, ‖z‖ ≤ Q → φ s t z = ψ R s t z := fun z hz => hC' hsT htT hz le_rfl
    have heq : φ s t ⁻¹' (A ∩ closedBall (0 : Phase) n) = ψ R s t ⁻¹' (A ∩ closedBall (0 : Phase) n) := by
      ext z
      simp only [mem_preimage]
      constructor
      · intro hz
        have hz1 : ‖φ s t z‖ ≤ n := by simpa using hz.2
        have hzQ : ‖z‖ ≤ Q := by
          have := norm_le_vlasovRadius (γ := fun r => φ r t z) (g := fun r => G r (φ r t z).1)
            hT0 hC0 (fun r _ => hderiv t z r) (fun r _ => hC _ _) (s := s) (t := t)
            (abs_le.1 hsT) (abs_le.1 htT) hz1
          simpa [hself] using this
        rwa [← hφeq z hzQ]
      · intro hz
        have hz1 : ‖ψ R s t z‖ ≤ n := by simpa using hz.2
        have hzQ : ‖z‖ ≤ Q := by
          have := hA R t z hT0 (abs_le.1 hsT) (abs_le.1 htT) hz1
          rwa [(hψ R).self] at this
        rwa [hφeq z hzQ]
    rw [heq]
    exact (hψmp R s t).measure_preimage hAn.nullMeasurableSet
  have e1 : φ s t ⁻¹' A = ⋃ n : ℕ, φ s t ⁻¹' (A ∩ closedBall (0 : Phase) n) := by
    ext z
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_ge ‖φ s t z‖
      exact ⟨n, hz, hn⟩
    · rintro ⟨n, hz, -⟩; exact hz
  have e2 : A = ⋃ n : ℕ, A ∩ closedBall (0 : Phase) n := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact ⟨n, hz, hn⟩
    · rintro ⟨n, hz, -⟩; exact hz
  have hmono : Monotone fun n : ℕ => A ∩ closedBall (0 : Phase) n := fun m n hmn =>
    inter_subset_inter_right _ (closedBall_subset_closedBall (by exact_mod_cast hmn))
  have hmono' : Monotone fun n : ℕ => φ s t ⁻¹' (A ∩ closedBall (0 : Phase) n) := fun m n hmn =>
    preimage_mono (hmono hmn)
  calc volume (φ s t ⁻¹' A) = volume (⋃ n : ℕ, φ s t ⁻¹' (A ∩ closedBall (0 : Phase) n)) := by
        rw [← e1]
    _ = ⨆ n : ℕ, volume (φ s t ⁻¹' (A ∩ closedBall (0 : Phase) n)) :=
        hmono'.measure_iUnion
    _ = ⨆ n : ℕ, volume (A ∩ closedBall (0 : Phase) n) := by simp only [hset]
    _ = volume (⋃ n : ℕ, A ∩ closedBall (0 : Phase) n) := hmono.measure_iUnion.symm
    _ = volume A := by rw [← e2]

/-- The frozen field of a solution on `J ⊇ [0, T₀]` is continuous, bounded and locally
Lipschitz uniformly in time (L-M). Hint: `[0, T₀] ⊆ J` (`ordConnected`); `field_continuous`
composed with the clamp; `field_bounded` with `a = 0`, `b = T₀`; Lipschitz on balls from the
bound of `field_fderiv_continuous` on the compact `[0, T₀] × closedBall 0 R` as in
`IsClassicalVPSolution.exists_lipschitzOn`. -/
theorem IsClassicalVPSolutionOn.frozenField_props {ω : ℝ} {J : Set ℝ} {f : ℝ → Phase → ℝ}
    {T₀ : ℝ} (hf : IsClassicalVPSolutionOn ω J f) (h0 : (0 : ℝ) ∈ J) (hT₀ : T₀ ∈ J)
    (hT₀0 : 0 ≤ T₀) :
    Continuous (fun p : ℝ × Pos => frozenField ω f T₀ p.1 p.2) ∧
      (∃ C : ℝ, ∀ s x, ‖frozenField ω f T₀ s x‖ ≤ C) ∧
      ∀ R : ℝ, ∃ L : NNReal, ∀ s,
        LipschitzOnWith L (frozenField ω f T₀ s) (Metric.closedBall 0 R) := by
  have hIJ : Icc 0 T₀ ⊆ J := hf.ordConnected.out h0 hT₀
  have hclamp : ∀ s, max 0 (min T₀ s) ∈ Icc 0 T₀ := fun s =>
    ⟨le_max_left _ _, max_le hT₀0 (min_le_left _ _)⟩
  have hcc : Continuous (fun s : ℝ => max 0 (min T₀ s)) := by fun_prop
  refine ⟨?_, ?_, ?_⟩
  · have := hf.field_continuous.comp_continuous (f := fun p : ℝ × Pos => (max 0 (min T₀ p.1), p.2))
      (by fun_prop) (fun p => ⟨hIJ (hclamp p.1), mem_univ _⟩)
    exact this
  · obtain ⟨C, hC⟩ := hf.field_bounded 0 h0 T₀ hT₀
    exact ⟨C, fun s x => hC _ (hclamp s) x⟩
  · intro R
    have hK : IsCompact (Icc 0 T₀ ×ˢ Metric.closedBall (0 : Pos) R) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    have hco : ContinuousOn (fun p : ℝ × Pos => fderiv ℝ (selfField ω f p.1) p.2)
        (Icc 0 T₀ ×ˢ Metric.closedBall (0 : Pos) R) :=
      hf.field_fderiv_continuous.mono (fun p hp => ⟨hIJ hp.1, mem_univ _⟩)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hco
    refine ⟨C.toNNReal, fun s => ?_⟩
    have hs := hclamp s
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun x _ => hf.field_differentiable _ (hIJ hs) x) (fun x hx => ?_) (convex_closedBall _ _)
    have := hC (max 0 (min T₀ s), x) ⟨hs, hx⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact this.trans (Real.le_coe_toNNReal C)

/-- Transport on `[0, T₀]` for a solution on `J` (M): `f_s (φ s t z) = f_t z` for
`s, t ∈ [0, T₀]`. Hint: as `vpSolution_comp_characteristic`, but on the interval: for
`r ∈ [0, T₀] ⊆ J` (open), `f` is differentiable at `(r, φ r t z)` (`contDiffOn`,
`IsOpen.mem_nhds`), and the chain rule with `equation` gives derivative `0`;
`constant_of_has_deriv_right_zero` (Mathlib `MeanValue`) on `[0, T₀]`. -/
theorem IsClassicalVPSolutionOn.comp_flow_eq {ω : ℝ} {J : Set ℝ} {f : ℝ → Phase → ℝ} {T₀ : ℝ}
    (hf : IsClassicalVPSolutionOn ω J f) (h0 : (0 : ℝ) ∈ J) (hT₀ : T₀ ∈ J)
    {G : ℝ → Pos → Pos} {φ : ℝ → ℝ → Phase → Phase}
    (hderiv : ∀ t z s, HasDerivAt (fun r => φ r t z) ((φ s t z).2, G s (φ s t z).1) s)
    (hG : ∀ s ∈ Icc 0 T₀, G s = selfField ω f s) (hself : ∀ t z, φ t t z = z) :
    ∀ s ∈ Icc 0 T₀, ∀ t ∈ Icc 0 T₀, ∀ z, f s (φ s t z) = f t z := by
  intro s hs t ht z
  have hIJ : Icc 0 T₀ ⊆ J := hf.ordConnected.out h0 hT₀
  have hd : ∀ r ∈ Icc 0 T₀, HasDerivAt (fun r => f r (φ r t z)) 0 r := fun r hr => by
    have hrJ : r ∈ J := hIJ hr
    have hcurve : HasDerivAt (fun r => (r, φ r t z))
        (1, ((φ r t z).2, selfField ω f r (φ r t z).1)) r := by
      have := (hasDerivAt_id r).prodMk (hderiv t z r)
      rwa [hG r hr] at this
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × Phase => f p.1 p.2) (r, φ r t z) :=
      (hf.contDiffOn.differentiableOn one_ne_zero _ ⟨hrJ, mem_univ _⟩).differentiableAt
        ((hf.isOpen.prod isOpen_univ).mem_nhds ⟨hrJ, mem_univ _⟩)
    have := hdiff.hasFDerivAt.comp_hasDerivAt r hcurve
    have e := hf.equation r hrJ (φ r t z).1 (φ r t z).2
    exact this.congr_deriv (by simpa using e)
  have hconst := constant_of_has_deriv_right_zero (f := fun r => f r (φ r t z)) (a := 0) (b := T₀)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt)
  have h1 := hconst s hs
  have h2 := hconst t ht
  simp only [hself] at h2
  rw [h1, ← h2]

/-- A classical solution on `J ∋ 0, T₀` with `f 0 = f_in` has a Lagrangian frame on `[0, T₀]`. -/
theorem exists_vpFlowOn {ω : ℝ} {J : Set ℝ} {f : ℝ → Phase → ℝ} {fin : Phase → ℝ} {T₀ : ℝ}
    (hf : IsClassicalVPSolutionOn ω J f) (h0 : (0 : ℝ) ∈ J) (hT₀ : T₀ ∈ J) (hT₀0 : 0 ≤ T₀)
    (hf0 : f 0 = fin) : ∃ G φ, IsVPFlowOn ω f fin T₀ G φ := by
  obtain ⟨hGc, hGb, hGL⟩ := hf.frozenField_props h0 hT₀ hT₀0
  obtain ⟨φ, hself, hderiv, hcomp, hcont, hmp⟩ := exists_flow_of_bounded_lipschitzOnBall hGc hGb hGL
  have hGeq : ∀ s ∈ Icc 0 T₀, frozenField ω f T₀ s = selfField ω f s := by
    intro s hs
    funext x
    rw [frozenField, min_eq_right hs.2, max_eq_right hs.1]
  have htr := hf.comp_flow_eq h0 hT₀ hderiv hGeq hself
  refine ⟨frozenField ω f T₀, φ, hT₀0, hGeq, hGc, hGb, hself, hderiv, hcomp, hcont, hmp, ?_⟩
  intro t ht z
  rw [← hf0, htr 0 ⟨le_rfl, hT₀0⟩ t ht z]

/-- The self field of the time-reversed solution: `E[g](t) = E[f](-t)` for
`g(t, x, v) = f(-t, x, -v)` (`v ↦ -v` preserves Lebesgue measure). -/
theorem selfField_timeReverse (ω : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) :
    selfField ω (CoulombCutoff.timeReverse f) t = selfField ω f (-t) := by
  set e := LinearIsometryEquiv.neg ℝ (E := Pos)
  have h : ∀ y, spatialDensity (CoulombCutoff.timeReverse f) t y = spatialDensity f (-t) y :=
    fun y => e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (fun v => f (-t) (y, v))
  funext x
  simp only [selfField, h]

end CoulombCutoff
