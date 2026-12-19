module

public import CoulombCutoff.Long.S6Visits.Cylinders
public import CoulombCutoff.Long.S6Visits.Flux
public import CoulombCutoff.Long.S6Visits.FluxFree
public import CoulombCutoff.Long.S6Visits.RefBound
public import CoulombCutoff.Long.S6Visits.CylGeomAux

/-!
# The geometric computation of the cylinder probabilities (rev3 §6.1, auxiliary)

Auxiliary file for `sum_cylinder_prob_geom` (rev3 L2089-2111; node B.6.4, R3.6.4):
`|∑_k m_k^σ - π ε² ∫_a^b J_g| ≤ C ε² d_*`, where `m_k^σ` is the probability of the cylinder test
at the start `t_k` under `μ_{t_k} ⊗ μ_{t_k}`, `μ_t = g_t dz`, and `J_g(t) = ∫∫ |u| g_t g_t`.

Route (the paper's, rev3 L2091-2104), for one subinterval `[t, t + l]`, `l ≤ H`, with
`r = ε + σ C₂ H η = ε (1 + σ C₂ d_*)`:
* `cylinder_trim`: changing the ends of the cylinder (`s_* ∈ [-σb, l + σb]` against `[0, l]`)
  costs `O(r² (Hη + εη))` (`cylEnds_row_le`: bounded density and `∫ ⟨v'⟩^{-n}/|v - v'| dv' < ∞`);
* `cylCore_transport`: the untrimmed cylinder `cylCore (C₁η) r l` has probability
  `π r² ∫_t^{t+l} J^{C₁η}_g + O(r² (l + r) · flux)` ("transport both densities to time `t + s`
  and common position `x + sv`");
* `cylJ_slow`: omitting the slow velocities `|u| < C₁ η` costs `O(l η⁴)`;
* `cylJ_bounds`: `|∫_I J^c_g| ≤ K₂ · flux(I)` (`g ≤ C W_t ≤ C' W(x - tv, v)`).
`cylGeom_interval` combines these for one subinterval, `cylGeom_large` sums over the partition
(`cylGeom_partition_integral`, `K H ≤ 2h₀ + 1`, `η²/d_* ≤ η ≤ d_*`) for `N ≥ N₀`
(`cylGeom_threshold`: `C₂ d_* ≤ 1`, `(1 + C₂) ε ≤ 1`), and `cylGeom_small` treats `N < N₀` crudely
(`m_k ≤ 1`, all scales bounded below).

The flux of an interval is `cylFlux W t l = ∫_t^{t+l} ∫ |u| W(x - sv, v) W(x - sv', v')`, an
iterated Bochner integral; for a fixed time the inner integral may diverge (no first moment), so
all bounds are stated after time integration.

Differs from the paper: the cost of the ends is computed from the pointwise bound
`g ≤ K ⟨v⟩^{-n}` row by row; the paper's `O(H + ε + N^{-1})` product error becomes `O(l + r)`
since `g` itself is transported exactly by the characteristics (no comparison with `f` here; that
is `sum_cylinder_prob_transfer`).

Proof status: all declarations of this file are proved. `cylCore_transport` rests on the leaves
of `CylGeomAux.lean`: `cylPair_flat_eq`, `cylFlat_lintegral_eq` (via `cylAxis_lintegral`) and
`refDensity_transport_sub_le` (risk M each).

Main declarations: `cylPairProb`, `cylCore`, `cylEnds`, `cylJ`, `cylFlux`, `cylCore_transport`,
`cylEnds_row_le`, `cylJ_slow`, `cylinder_trim`, `cylGeom_interval`, `cylGeom_large`,
`cylGeom_small`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The probability `(μ_t ⊗ μ_t){P}` of a two-point test under the reference law at time `t`
(the raw form of `pairProb (vlasovMeasure g t) P`; auxiliary, B.6.4). -/
noncomputable def cylPairProb (g : ℝ → Phase → ℝ) (t : ℝ) (P : Phase → Phase → Prop) : ℝ :=
  ((vlasovMeasure g t).prod (vlasovMeasure g t)).real {p : Phase × Phase | P p.1 p.2}

/-- The untrimmed cylinder test of radius `ρ` and length `l` with velocity threshold `c_v`:
`|u| ≥ c_v`, `|y + s_* u| ≤ ρ`, `0 ≤ s_* ≤ l` (auxiliary, B.6.4). -/
def cylCore (cv ρ l : ℝ) (z z' : Phase) : Prop :=
  cv ≤ ‖z.2 - z'.2‖ ∧ ‖(z.1 - z'.1) + cylS z z' • (z.2 - z'.2)‖ ≤ ρ ∧ 0 ≤ cylS z z' ∧
    cylS z z' ≤ l

/-- The two ends of a cylinder: `|u| ≥ c_v`, `|y + s_* u| ≤ ρ` and `s_*` within `b(u)` of `0` or of
`l` (auxiliary, B.6.4). -/
def cylEnds (cv C₂ H η ε ρ l : ℝ) (z z' : Phase) : Prop :=
  cv ≤ ‖z.2 - z'.2‖ ∧ ‖(z.1 - z'.1) + cylS z z' • (z.2 - z'.2)‖ ≤ ρ ∧
    (|cylS z z'| ≤ cylB C₂ H η ε (z.2 - z'.2) ∨ |cylS z z' - l| ≤ cylB C₂ H η ε (z.2 - z'.2))

/-- `J^{c_v}_g(t) = ∫∫ 1_{|u| ≥ c_v} |u| g_t(x, v) g_t(x, v')` (auxiliary, B.6.4). -/
noncomputable def cylJ (g : ℝ → Phase → ℝ) (cv t : ℝ) : ℝ :=
  ∫ q : Pos × Pos × Pos, if cv ≤ ‖q.2.1 - q.2.2‖ then
    ‖q.2.1 - q.2.2‖ * g t (q.1, q.2.1) * g t (q.1, q.2.2) else 0

/-- The free flux of `[t, t + l]`: `∫_t^{t+l} ∫ |u| W(x - sv, v) W(x - sv', v')` (auxiliary,
B.6.4). -/
noncomputable def cylFlux (W : Phase → ℝ) (t l : ℝ) : ℝ :=
  ∫ s in Set.Icc t (t + l), ∫ q : Pos × Pos × Pos, visitFluxFree W s q

/-- `J^0_g` is the collision integrand of `sum_cylinder_prob_geom`. -/
theorem cylJ_zero (g : ℝ → Phase → ℝ) (t : ℝ) :
    cylJ g 0 t = ∫ q : Pos × Pos × Pos, ‖q.2.1 - q.2.2‖ * g t (q.1, q.2.1) * g t (q.1, q.2.2) := by
  unfold cylJ
  congr 1
  ext q
  simp only [norm_nonneg, ↓reduceIte]

/-! ### The untrimmed cylinder -/

/-- **The untrimmed cylinder** (rev3 L2091-2104; B.6.4): for `t ≥ 0`, `0 ≤ l ≤ 1`,
`t + l ≤ T`, `0 ≤ ρ ≤ 1`, `c_v > 0`,
`|(μ_t ⊗ μ_t){cylCore c_v ρ l} - π ρ² ∫_t^{t+l} J^{c_v}_g| ≤ C ρ² (l + ρ) cylFlux W t l`.

Proof: in the flat coordinates `p = (v, v', y, X)`, `x = X - s_* v`, `x' = x + y`
(`cylPair_flat_eq`), the probability is
`A = ∫_{cylFlatSet} g_t(X - s_* v, v) g_t(X - s_* v + y, v')`.
Transport (`refDensity_transport_sub_le`, `|y + s_* u| ≤ ρ`) and `g_τ ≤ C W(x - τv, v)`
(`refDensity_free_le`) give `|A - B| ≤ E` (`cylFlat_sandwich`), with
`B = ∫_{cylFlatSet} g_{t+s_*}(X, v) g_{t+s_*}(X, v')` and
`E = ∫_{cylFlatSet} 4 C₀² (l + ρ) W(X - (t+s_*)v, v) W(X - (t+s_*)v', v')`. Integrating over the
axis of the cylinder (`cylFlat_lintegral_eq`), `B = π ρ² ∫_t^{t+l} J^{c_v}_g` (`cylFlat_main`) and
`E ≤ π ρ² 4 C₀² (l + ρ) cylFlux W t l` (`cylFlat_err`).

Differs from the paper: the paper transports `f` and compares with `g` (`O(H + ε + N^{-1})`); here
`g` is transported exactly along the characteristics, so the error is `O(l + ρ)`, and the
comparison runs in `[0, ∞]` (`A ≤ B + E`, `B ≤ A + E`). -/
theorem cylCore_transport :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ t l ρ cv : ℝ, 0 ≤ t → 0 ≤ l → l ≤ 1 → t + l ≤ T → 0 ≤ ρ → ρ ≤ 1 →
      0 < cv →
      |cylPairProb (referenceDensity ϕ Cg W fin φ N) t (cylCore cv ρ l) -
          Real.pi * ρ ^ 2 * ∫ s in Set.Icc t (t + l), cylJ (referenceDensity ϕ Cg W fin φ N) cv s| ≤
        C * ρ ^ 2 * (l + ρ) * cylFlux W t l := by
  intro ω T β c κ W n fin ϕ Cg hD
  obtain ⟨Ca, hCa, hfree⟩ := refDensity_free_le ω T β c κ W n fin ϕ Cg hD
  obtain ⟨Cd, hCd, hsub⟩ := refDensity_transport_sub_le ω T β c κ W n fin ϕ Cg hD
  obtain ⟨K, -, hb⟩ := visitRef_bounds ω T β c κ W n fin ϕ Cg hD
  obtain ⟨Cb, Cσ, Csα, hrb⟩ := referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier
    hD.mollifierConstant
  set C₀ : ℝ := Ca + Cd with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨Real.pi * (4 * C₀ ^ 2), by positivity,
    fun f φ hsol N hN t l ρ cv ht hl hl1 htl hρ hρ1 hcv => ?_⟩
  set g := referenceDensity ϕ Cg W fin φ N with hg
  obtain ⟨hgc1, -, hg3⟩ := hrb f hsol.solution hsol.initial φ hsol.characteristic N hN
  have hgc : Continuous (fun q : ℝ × Phase => g q.1 q.2) := hgc1.continuous
  have hWc : Continuous W := hD.datum.W_contDiff.continuous
  have hWp := hD.datum.W_pos
  have hgt : Continuous (g t) := (hg3 t ⟨by linarith, by linarith⟩).1.continuous
  have htT : t ∈ Set.Icc (0 : ℝ) T := ⟨ht, by linarith⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure g t) := (hb f φ hsol N hN t htT).1
  -- the two bounds with the common constant `C₀`
  have hfr : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ X v : Pos,
      0 ≤ g τ (X, v) ∧ g τ (X, v) ≤ C₀ * W (X - τ • v, v) := by
    intro τ hτ X v
    obtain ⟨h1, h2⟩ := hfree f φ hsol N hN τ hτ X v
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (by linarith) (hWp _).le)⟩
  have hsb : ∀ s, 0 ≤ s → s ≤ 1 → t + s ≤ T → ∀ X v w : Pos, ‖w‖ ≤ 1 →
      |g t (X - s • v + w, v) - g (t + s) (X, v)| ≤ C₀ * (s + ‖w‖) * W (X - (t + s) • v, v) := by
    intro s hs0 hs1 hts X v w hw
    refine (hsub f φ hsol N hN t s ht hs0 hs1 hts X v w hw).trans ?_
    have h0 : 0 ≤ (s + ‖w‖) * W (X - (t + s) • v, v) := by
      have := hWp (X - (t + s) • v, v); positivity
    calc Cd * (s + ‖w‖) * W (X - (t + s) • v, v) = Cd * ((s + ‖w‖) * W (X - (t + s) • v, v)) := by
          ring
      _ ≤ C₀ * ((s + ‖w‖) * W (X - (t + s) • v, v)) :=
          mul_le_mul_of_nonneg_right (by linarith) h0
      _ = _ := by ring
  clear_value g
  clear hg3 hgc1 hrb hfree hsub hb
  -- the flat integrands
  have hsp := cylFlatS_measurable
  obtain ⟨Φb, hΦb⟩ : ∃ Φb : ℝ → Pos × Pos × Pos → ENNReal, ∀ s q, Φb s q =
      ENNReal.ofReal (g (t + s) (q.1, q.2.1)) * ENNReal.ofReal (g (t + s) (q.1, q.2.2)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Φe, hΦe⟩ : ∃ Φe : ℝ → Pos × Pos × Pos → ENNReal, ∀ s q, Φe s q =
      ENNReal.ofReal (4 * C₀ ^ 2 * (l + ρ) * (W (q.1 - (t + s) • q.2.1, q.2.1) *
        W (q.1 - (t + s) • q.2.2, q.2.2))) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨aF, haF⟩ : ∃ aF : Pos × Pos × Pos × Pos → ENNReal, ∀ p, aF p =
      ENNReal.ofReal (g t (p.2.2.2 - cylFlatS p • p.1, p.1)) *
        ENNReal.ofReal (g t (p.2.2.2 - cylFlatS p • p.1 + p.2.2.1, p.2.1)) := ⟨_, fun _ => rfl⟩
  have hΦbm : Measurable (Function.uncurry Φb) := by
    have e : Function.uncurry Φb = fun x : ℝ × (Pos × Pos × Pos) =>
        ENNReal.ofReal (g (t + x.1) (x.2.1, x.2.2.1)) *
          ENNReal.ofReal (g (t + x.1) (x.2.1, x.2.2.2)) := funext fun x => hΦb x.1 x.2
    rw [e]; fun_prop
  have hΦem : Measurable (Function.uncurry Φe) := by
    have e : Function.uncurry Φe = fun x : ℝ × (Pos × Pos × Pos) =>
        ENNReal.ofReal (4 * C₀ ^ 2 * (l + ρ) * (W (x.2.1 - (t + x.1) • x.2.2.1, x.2.2.1) *
          W (x.2.1 - (t + x.1) • x.2.2.2, x.2.2.2))) := funext fun x => hΦe x.1 x.2
    rw [e]; fun_prop
  have haFm : Measurable aF := by
    rw [show aF = _ from funext haF]; fun_prop
  have hbFm : Measurable
      (fun p : Pos × Pos × Pos × Pos => Φb (cylFlatS p) (p.2.2.2, p.1, p.2.1)) := by
    have e : (fun p : Pos × Pos × Pos × Pos => Φb (cylFlatS p) (p.2.2.2, p.1, p.2.1)) =
        fun p => ENNReal.ofReal (g (t + cylFlatS p) (p.2.2.2, p.1)) *
          ENNReal.ofReal (g (t + cylFlatS p) (p.2.2.2, p.2.1)) := funext fun p => hΦb _ _
    rw [e]; fun_prop
  -- the sandwich, the main term and the error term
  obtain ⟨hAB, hBA⟩ := cylFlat_sandwich (cv := cv) hWp hC₀0 ht hl1 htl hρ1 hfr hsb haF
    (bF := fun p => Φb (cylFlatS p) (p.2.2.2, p.1, p.2.1)) (fun p => hΦb _ _)
    (eF := fun p => Φe (cylFlatS p) (p.2.2.2, p.1, p.2.1)) (fun p => hΦe _ _) haFm hbFm
  have hBJ := cylFlat_main (l := l) hcv hρ hΦbm hΦb
    (fun τ hτ z => (hfr τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ z.1 z.2).1)
  have hEle := cylFlat_err hWc (K₀ := 4 * C₀ ^ 2 * (l + ρ)) (l := l) (by positivity) hcv hρ hΦem
    hΦe
  have hPA : (vlasovMeasure g t).prod (vlasovMeasure g t)
      {p : Phase × Phase | cylCore cv ρ l p.1 p.2} =
      ∫⁻ p, (cylFlatSet cv ρ l).indicator aF p := by
    rw [show aF = _ from funext haF]
    exact cylPair_flat_eq hgt cv ρ l
  set A := ∫⁻ p, (cylFlatSet cv ρ l).indicator aF p with hAdef
  set B := ∫⁻ p, (cylFlatSet cv ρ l).indicator
    (fun p => Φb (cylFlatS p) (p.2.2.2, p.1, p.2.1)) p with hBdef
  set E := ∫⁻ p, (cylFlatSet cv ρ l).indicator
    (fun p => Φe (cylFlatS p) (p.2.2.2, p.1, p.2.1)) p with hEdef
  set Jl := ∫⁻ τ in Set.Icc t (t + l), ∫⁻ q : Pos × Pos × Pos,
    ENNReal.ofReal (if cv ≤ ‖q.2.1 - q.2.2‖ then
      ‖q.2.1 - q.2.2‖ * g τ (q.1, q.2.1) * g τ (q.1, q.2.2) else 0) with hJl
  set Fl := ∫⁻ τ in Set.Icc t (t + l), ∫⁻ q : Pos × Pos × Pos,
    ENNReal.ofReal (visitFluxFree W τ q) with hFl
  -- finiteness
  have hFlfin : Fl < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono_set (Set.Icc_subset_Icc ht htl)) ?_
    exact flux_free_lintegral_lt_top hD.datum hD.time_pos
  have hAfin : A ≠ ⊤ := by rw [← hPA]; exact measure_ne_top _ _
  have hRfin : ENNReal.ofReal (Real.pi * ρ ^ 2) * (ENNReal.ofReal (4 * C₀ ^ 2 * (l + ρ)) * Fl)
      ≠ ⊤ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFlfin)).ne
  have hEfin : E ≠ ⊤ := ne_top_of_le_ne_top hRfin hEle
  have hBfin : B ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hAfin, hEfin⟩) hBA
  -- back to real numbers
  have hP : cylPairProb g t (cylCore cv ρ l) = A.toReal := by
    unfold cylPairProb
    rw [Measure.real, hPA]
  have hJ : ∫ s in Set.Icc t (t + l), cylJ g cv s = Jl.toReal :=
    cylJ_setIntegral_eq_toReal cv hgc hWc hWp ht htl hfr hFlfin
  have hF : cylFlux W t l = Fl.toReal := flux_setIntegral_eq_toReal hWc hWp t (t + l) hFlfin.ne
  have r1 : A.toReal ≤ B.toReal + E.toReal := by
    rw [← ENNReal.toReal_add hBfin hEfin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hBfin, hEfin⟩) hAB
  have r2 : B.toReal ≤ A.toReal + E.toReal := by
    rw [← ENNReal.toReal_add hAfin hEfin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hAfin, hEfin⟩) hBA
  have r3 : B.toReal = Real.pi * ρ ^ 2 * Jl.toReal := by
    rw [hBJ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have r4 : E.toReal ≤ Real.pi * ρ ^ 2 * (4 * C₀ ^ 2 * (l + ρ) * Fl.toReal) := by
    refine (ENNReal.toReal_mono hRfin hEle).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  rw [hP, hJ, hF, abs_le]
  have e : Real.pi * (4 * C₀ ^ 2) * ρ ^ 2 * (l + ρ) * Fl.toReal =
      Real.pi * ρ ^ 2 * (4 * C₀ ^ 2 * (l + ρ) * Fl.toReal) := by ring
  rw [e]
  constructor <;> linarith



/-! ### Measurability and the flux -/

/-- Measurability of the ends test (auxiliary). -/
theorem cylEnds_measurableSet (cv C₂ H η ε ρ l : ℝ) :
    MeasurableSet {p : Phase × Phase | cylEnds cv C₂ H η ε ρ l p.1 p.2} := by
  unfold cylEnds cylS cylB
  have hu : Measurable (fun p : Phase × Phase => ‖p.1.2 - p.2.2‖) := by fun_prop
  have hs : Measurable (fun p : Phase × Phase =>
      -inner ℝ (p.1.1 - p.2.1) (p.1.2 - p.2.2) / ‖p.1.2 - p.2.2‖ ^ 2) := by fun_prop
  have hb : Measurable (fun p : Phase × Phase =>
      C₂ * (H * η + ε * η / ‖p.1.2 - p.2.2‖) / ‖p.1.2 - p.2.2‖) := by fun_prop
  have hA : MeasurableSet {p : Phase × Phase | cv ≤ ‖p.1.2 - p.2.2‖} :=
    measurableSet_le measurable_const hu
  have hB : MeasurableSet {p : Phase × Phase | ‖p.1.1 - p.2.1 + (-inner ℝ (p.1.1 - p.2.1)
      (p.1.2 - p.2.2) / ‖p.1.2 - p.2.2‖ ^ 2) • (p.1.2 - p.2.2)‖ ≤ ρ} :=
    measurableSet_le (by fun_prop) measurable_const
  have hC : MeasurableSet {p : Phase × Phase | |-inner ℝ (p.1.1 - p.2.1) (p.1.2 - p.2.2) /
      ‖p.1.2 - p.2.2‖ ^ 2| ≤ C₂ * (H * η + ε * η / ‖p.1.2 - p.2.2‖) / ‖p.1.2 - p.2.2‖} :=
    measurableSet_le hs.abs hb
  have hD : MeasurableSet {p : Phase × Phase | |-inner ℝ (p.1.1 - p.2.1) (p.1.2 - p.2.2) /
      ‖p.1.2 - p.2.2‖ ^ 2 - l| ≤ C₂ * (H * η + ε * η / ‖p.1.2 - p.2.2‖) / ‖p.1.2 - p.2.2‖} :=
    measurableSet_le (hs.sub measurable_const).abs hb
  exact hA.inter (hB.inter (hC.union hD))

/-- The free flux is integrable in time on `[0, T]`, nonnegative, and its integral over
`[a, b] ⊆ [0, T]` is bounded by a constant of the datum (auxiliary; `eq:flux`). -/
theorem cylFlux_facts {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin)
    {T : ℝ} (hT : 0 < T) : ∃ P0 : ℝ, 0 ≤ P0 ∧
    IntegrableOn (fun s => ∫ q : Pos × Pos × Pos, visitFluxFree W s q) (Set.Icc (0 : ℝ) T) ∧
    (∀ s, 0 ≤ ∫ q : Pos × Pos × Pos, visitFluxFree W s q) ∧
    ∀ a b : ℝ, 0 ≤ a → b ≤ T →
      ∫ s in Set.Icc a b, ∫ q : Pos × Pos × Pos, visitFluxFree W s q ≤ P0 := by
  have hfin : ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ q : Pos × Pos × Pos,
      ENNReal.ofReal (visitFluxFree W t q) < ⊤ := flux_free_lintegral_lt_top hD hT
  have hWc : Continuous W := hD.W_contDiff.continuous
  have hΦ := visitFluxFree_integrable hWc hD.W_pos hfin
  have hint : IntegrableOn (fun s => ∫ q : Pos × Pos × Pos, visitFluxFree W s q)
      (Set.Icc (0 : ℝ) T) := hΦ.integral_prod_left
  have hnn : ∀ s, 0 ≤ ∫ q : Pos × Pos × Pos, visitFluxFree W s q := fun s =>
    integral_nonneg fun q => visitFluxFree_nonneg hD.W_pos s q
  refine ⟨∫ s in Set.Icc (0 : ℝ) T, ∫ q : Pos × Pos × Pos, visitFluxFree W s q,
    setIntegral_nonneg measurableSet_Icc fun s _ => hnn s, hint, hnn, fun a b ha hb => ?_⟩
  by_cases hab : a ≤ b
  · exact setIntegral_mono_set hint (Filter.Eventually.of_forall fun s => hnn s)
      (Filter.Eventually.of_forall (Set.Icc_subset_Icc ha hb))
  · rw [Set.Icc_eq_empty hab, Measure.restrict_empty, integral_zero_measure]
    exact setIntegral_nonneg measurableSet_Icc fun s _ => hnn s

/-- `J^{c_v}_g` is integrable on `[0, T]` and `|∫_t^{t+l} J^{c_v}_g| ≤ K₂ · cylFlux W t l`
(auxiliary; `g_t ≤ C W_t ≤ C' W(x - tv, v)`, as in `sum_cylinder_prob_transfer`). -/
theorem cylJ_bounds :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∃ K₂ : ℝ, 0 ≤ K₂ ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ cv : ℝ,
      IntegrableOn (fun s => cylJ (referenceDensity ϕ Cg W fin φ N) cv s) (Set.Icc (0 : ℝ) T) ∧
      ∀ t l : ℝ, 0 ≤ t → 0 ≤ l → t + l ≤ T →
        |∫ s in Set.Icc t (t + l), cylJ (referenceDensity ϕ Cg W fin φ N) cv s| ≤
          K₂ * cylFlux W t l := by
  intro ω T β c κ W n fin ϕ Cg hD
  obtain ⟨Cb, Cσ, Csα, hrb⟩ := referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier
    hD.mollifierConstant
  obtain ⟨Cw, hCw, hW⟩ := weight_bound ω hD.sign T hD.time_pos W n fin hD.datum
  have hfin : ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ q : Pos × Pos × Pos,
      ENNReal.ofReal (visitFluxFree W t q) < ⊤ := flux_free_lintegral_lt_top hD.datum hD.time_pos
  have hWc : Continuous W := hD.datum.W_contDiff.continuous
  have hWp := hD.datum.W_pos
  have hΦint := visitFluxFree_integrable hWc hWp hfin
  set K₂ : ℝ := (|Cb| * Cw) ^ 2 with hK₂
  refine ⟨K₂, by positivity, fun f φ hsol N hN cv => ?_⟩
  obtain ⟨hgc, -, hg3⟩ := hrb f hsol.solution hsol.initial φ hsol.characteristic N hN
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set F : ℝ → Pos × Pos × Pos → ℝ := fun t q => if cv ≤ ‖q.2.1 - q.2.2‖ then
    ‖q.2.1 - q.2.2‖ * g t (q.1, q.2.1) * g t (q.1, q.2.2) else 0 with hF
  have hFm : AEStronglyMeasurable (fun p : ℝ × (Pos × Pos × Pos) => F p.1 p.2)
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod volume) := by
    have hgc' := hgc.continuous
    have hc : Continuous (fun p : ℝ × (Pos × Pos × Pos) =>
        ‖p.2.2.1 - p.2.2.2‖ * g p.1 (p.2.1, p.2.2.1) * g p.1 (p.2.1, p.2.2.2)) := by fun_prop
    have hm : Measurable (fun p : ℝ × (Pos × Pos × Pos) => ‖p.2.2.1 - p.2.2.2‖) := by fun_prop
    have hset : MeasurableSet {p : ℝ × (Pos × Pos × Pos) | cv ≤ ‖p.2.2.1 - p.2.2.2‖} :=
      measurableSet_le measurable_const hm
    exact (Measurable.ite hset hc.measurable measurable_const).aestronglyMeasurable
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ q, ‖F t q‖ ≤ K₂ * visitFluxFree W t q := by
    intro t ht q
    have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨-, hpos, -, -, -, -, hbd, -⟩ := hg3 t ht'
    have key : ∀ x v : Pos, 0 ≤ g t (x, v) ∧ g t (x, v) ≤ |Cb| * Cw * W (x - t • v, v) := by
      intro x v
      obtain ⟨-, w1, -⟩ := hW f hsol.solution hsol.initial φ hsol.characteristic t ht' x v
      have b1 := hbd (x, v)
      have g0 := (hpos (x, v)).le
      unfold transportedWeight at b1
      have n1 := norm_nonneg (fderiv ℝ (g t) (x, v))
      have n3 : 0 ≤ g t (x, v) * ‖score g t (x, v)‖ ^ 2 := by positivity
      refine ⟨g0, ?_⟩
      calc g t (x, v) ≤ Cb * W (φ 0 t (x, v)) := by linarith
        _ ≤ |Cb| * W (φ 0 t (x, v)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hWp _).le
        _ ≤ |Cb| * (Cw * W (x - t • v, v)) := mul_le_mul_of_nonneg_left w1 (abs_nonneg _)
        _ = |Cb| * Cw * W (x - t • v, v) := by ring
    obtain ⟨g1, gb1⟩ := key q.1 q.2.1
    obtain ⟨g2, gb2⟩ := key q.1 q.2.2
    have hΦ : visitFluxFree W t q = ‖q.2.1 - q.2.2‖ * W (q.1 - t • q.2.1, q.2.1) *
        W (q.1 - t • q.2.2, q.2.2) := rfl
    have hn := norm_nonneg (q.2.1 - q.2.2)
    have hle : ‖F t q‖ ≤ ‖q.2.1 - q.2.2‖ * g t (q.1, q.2.1) * g t (q.1, q.2.2) := by
      simp only [hF]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      · rw [norm_zero]; positivity
    refine hle.trans ?_
    rw [hΦ, hK₂]
    have hw1 : 0 ≤ |Cb| * Cw * W (q.1 - t • q.2.1, q.2.1) :=
      mul_nonneg (mul_nonneg (abs_nonneg _) hCw.le) (hWp _).le
    calc ‖q.2.1 - q.2.2‖ * g t (q.1, q.2.1) * g t (q.1, q.2.2)
        ≤ ‖q.2.1 - q.2.2‖ * (|Cb| * Cw * W (q.1 - t • q.2.1, q.2.1)) *
          (|Cb| * Cw * W (q.1 - t • q.2.2, q.2.2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left gb1 hn) gb2 g2 (mul_nonneg hn hw1)
      _ = _ := by ring
  have hFi := visitFluxFree_integrable_of_le hWc hWp hfin hFm hpt
  refine ⟨hFi.integral_prod_left, fun t l ht hl htl => ?_⟩
  have hI : Set.Icc t (t + l) ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc ht htl
  have hμ : (volume.restrict (Set.Icc t (t + l))).prod (volume : Measure (Pos × Pos × Pos)) ≤
      (volume.restrict (Set.Icc (0 : ℝ) T)).prod (volume : Measure (Pos × Pos × Pos)) :=
    Measure.prod_mono (Measure.restrict_mono hI le_rfl) le_rfl
  have hFi' := hFi.mono_measure hμ
  have hΦi' := hΦint.mono_measure hμ
  have hmem : ∀ᵐ p ∂((volume.restrict (Set.Icc t (t + l))).prod
      (volume : Measure (Pos × Pos × Pos))), p.1 ∈ Set.Icc (0 : ℝ) T :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).mono
      fun p hp => hI hp
  show |∫ s in Set.Icc t (t + l), ∫ q, F s q| ≤ _
  rw [← integral_prod (fun p : ℝ × (Pos × Pos × Pos) => F p.1 p.2) hFi', ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hΦi'.const_mul K₂) ?_).trans (le_of_eq ?_)
  · filter_upwards [hmem] with p hp
    exact hpt p.1 hp p.2
  · rw [integral_const_mul, integral_prod _ hΦi']
    rfl

/-- **The slow velocities** (rev3 L2103-2104; B.6.4): for `[t, t + l] ⊆ [0, T]`, `c_v ≥ 0`,
`|∫_t^{t+l} J^{c_v}_g - ∫_t^{t+l} J^0_g| ≤ C l c_v⁴` ("omitting the slow velocities in the flux
costs `O_D(η⁴)` by the phase density bound").

Proof: at each time `s` the difference of the integrands is the slow part
`1_{|u| < c_v} |u| g_s(x, v) g_s(x, v') ≤ c_v K g_s(x, v) 1_{B(v, c_v)}(v')` (`g_s ≤ K`,
`visitRef_bounds`), of integral `≤ K c_v⁴ |B₁|` (`cylJ_sub_abs_le`; this holds whether or not the
Bochner integrals `J^{c_v}_g(s)`, `J^0_g(s)` converge); integrate over `[t, t + l]` (both
integrable, `cylJ_bounds`). Differs from the paper: no Fubini in time is needed. -/
theorem cylJ_slow :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ t l cv : ℝ, 0 ≤ t → 0 ≤ l → t + l ≤ T → 0 ≤ cv →
      |(∫ s in Set.Icc t (t + l), cylJ (referenceDensity ϕ Cg W fin φ N) cv s) -
          ∫ s in Set.Icc t (t + l), cylJ (referenceDensity ϕ Cg W fin φ N) 0 s| ≤
        C * l * cv ^ 4 := by
  intro ω T β c κ W n fin ϕ Cg hD
  obtain ⟨K, hK, hb⟩ := visitRef_bounds ω T β c κ W n fin ϕ Cg hD
  obtain ⟨K₂, -, hJ⟩ := cylJ_bounds ω T β c κ W n fin ϕ Cg hD
  obtain ⟨Cb, Cσ, Csα, hrb⟩ := referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier
    hD.mollifierConstant
  set V : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨K * V, by positivity, fun f φ hsol N hN t l cv ht hl htl hcv => ?_⟩
  set g := referenceDensity ϕ Cg W fin φ N with hg
  obtain ⟨-, -, hg3⟩ := hrb f hsol.solution hsol.initial φ hsol.characteristic N hN
  have hsub : Set.Icc t (t + l) ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc ht htl
  have hpt : ∀ s ∈ Set.Icc t (t + l), ‖cylJ g cv s - cylJ g 0 s‖ ≤ K * cv ^ 4 * V := by
    intro s hs
    have hsT := hsub hs
    obtain ⟨hprob, hbd⟩ := hb f φ hsol N hN s hsT
    have hs' : s ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [hsT.1], by linarith [hsT.2]⟩
    have hcont := (hg3 s hs').1.continuous
    have hmass : ∫⁻ z, ENNReal.ofReal (g s z) ≤ 1 := by
      have h1 := hprob.measure_univ
      unfold vlasovMeasure at h1
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
      exact h1.le
    have hgK : ∀ z, g s z ≤ K := fun z =>
      (hbd z).2.trans (mul_le_of_le_one_right hK.le (Real.rpow_le_one_of_one_le_of_nonpos
        (one_le_angleBr _) (by linarith [hD.datum.n_gt])))
    rw [Real.norm_eq_abs]
    exact cylJ_sub_abs_le hcont.measurable (fun z => (hbd z).1) hgK hmass hcv
  have hI := ((hJ f φ hsol N hN cv).1).mono_set hsub
  have hI0 := ((hJ f φ hsol N hN 0).1).mono_set hsub
  rw [← integral_sub hI hI0, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hpt).trans (le_of_eq ?_)
  rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  ring

/-! ### The ends of the cylinder -/

/-- **The ends of the cylinder, row bound** (rev3 L2094-2097; B.6.4): for every `z`,
`μ_s{z' : cylEnds c_v C₂ H η ε ρ l z z'} ≤ C ρ² C₂ (Hη + εη)`.

Informal proof: `g_s ≤ K ⟨v'⟩^{-n}` (`visitRef_bounds`). For fixed `v'` (`|u| ≥ c_v > 0`) the
`x'`-section consists of two solid cylinders of radius `ρ` and axial length `2 b(u) |u|`
(`s_* = (x' - x)·u/|u|²`), of volume `≤ 4π ρ² b(u) |u| = 4π ρ² C₂ (Hη + εη/|u|)`. Integrate
against `K ⟨v'⟩^{-n}`: `∫ ⟨v'⟩^{-n} dv' < ∞` (`n > 3`) and
`sup_v ∫ ⟨v'⟩^{-n}/|v - v'| dv' ≤ ∫_{B(v,1)} |v - v'|^{-1} + ∫ ⟨v'⟩^{-n} < ∞` (the paper's
"`∫ W_t(x', v')/|v - v'| dv'` is uniformly bounded").
Proof: `cylEnds_row_withDensity_le` (the box of
`cylSlab_volume_le` gives `8 b(u) |u| ρ²` per end instead of `2π ρ² b(u) |u|`). -/
theorem cylEnds_row_le :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
    ∀ cv C₂ H η ε ρ l : ℝ, 0 < cv → 0 ≤ C₂ → 0 ≤ H → 0 ≤ η → 0 ≤ ε → 0 ≤ ρ →
      vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s {z' | cylEnds cv C₂ H η ε ρ l z z'} ≤
        ENNReal.ofReal (C * ρ ^ 2 * C₂ * (H * η + ε * η)) := by
  intro ω T β c κ W n fin ϕ Cg hD
  obtain ⟨K, hK, hb⟩ := visitRef_bounds ω T β c κ W n fin ϕ Cg hD
  have hn := hD.datum.n_gt
  have hI0 : 0 ≤ ∫ w : Pos, angleBr w ^ (-n) :=
    integral_nonneg fun w => by unfold angleBr; positivity
  refine ⟨16 * K * (2 * Real.pi + ∫ w : Pos, angleBr w ^ (-n)), by positivity,
    fun f φ hsol N hN s hs z cv C₂ H η ε ρ l hcv hC₂ hH hη hε hρ => ?_⟩
  have hbd := (hb f φ hsol N hN s hs).2
  have hS : MeasurableSet {z' | cylEnds cv C₂ H η ε ρ l z z'} :=
    measurable_prodMk_left (cylEnds_measurableSet cv C₂ H η ε ρ l)
  exact cylEnds_row_withDensity_le hn hK.le (fun z' => (hbd z').2) z l hcv hC₂ hH hη hε hρ hS

/-- **Changing the ends of the cylinder** (rev3 L2094-2097; B.6.4): with `r = ε + σ C₂ H η ≥ 0`,
`|m^σ(t, l) - (μ_t ⊗ μ_t){cylCore (C₁η) r l}| ≤ C r² (Hη + εη)`.

Proof: the two tests differ only where `s_*` is within `b(u)` of `0` or `l` (`cylEnds`), so
`|P(A) - P(B)| ≤ P(E)`; integrate the row bound `cylEnds_row_le`. -/
theorem cylinder_trim :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, ∀ σ ∈ ({1, -1} : Set ℝ),
      0 ≤ cutoffScale β N + σ * (C₂ * visitStep β κ N * etaScale β N) →
      |cylPairProb (referenceDensity ϕ Cg W fin φ N) t
          (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N) l) -
        cylPairProb (referenceDensity ϕ Cg W fin φ N) t
          (cylCore (C₁ * etaScale β N)
            (cutoffScale β N + σ * (C₂ * visitStep β κ N * etaScale β N)) l)| ≤
      C * (cutoffScale β N + σ * (C₂ * visitStep β κ N * etaScale β N)) ^ 2 *
        (visitStep β κ N * etaScale β N + cutoffScale β N * etaScale β N) := by
  intro ω T β c κ W n fin ϕ Cg hD C₁ C₂ hC₁ hC₂
  obtain ⟨K, hK, hb⟩ := visitRef_bounds ω T β c κ W n fin ϕ Cg hD
  obtain ⟨Cr, hCr, hrow⟩ := cylEnds_row_le ω T β c κ W n fin ϕ Cg hD
  refine ⟨Cr * C₂, by positivity, fun f φ hsol N hN t ht l σ hσ hr => ?_⟩
  have := (hb f φ hsol N hN t ht).1
  obtain ⟨hε, hη, -, hH, -⟩ := cylKin_scales hD.beta_mem hD.kappa_mem (by omega : 1 ≤ N)
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set H := visitStep β κ N with hHdef
  set η := etaScale β N with hηdef
  set ε := cutoffScale β N with hεdef
  set r := ε + σ * (C₂ * H * η) with hrdef
  set μ := vlasovMeasure g t with hμ
  set A := {p : Phase × Phase | cylinderTest σ C₁ C₂ H η ε l p.1 p.2} with hA
  set B := {p : Phase × Phase | cylCore (C₁ * η) r l p.1 p.2} with hB
  set E := {p : Phase × Phase | cylEnds (C₁ * η) C₂ H η ε r l p.1 p.2} with hE
  have hσ' : σ = 1 ∨ σ = -1 := by simpa using hσ
  have hbnn : ∀ u : Pos, 0 ≤ cylB C₂ H η ε u := fun u =>
    kinB_nonneg hC₂.le hH.le hη.le hε.le u
  have hAB : A ⊆ B ∪ E := by
    rintro p ⟨h1, h2, h3, h4⟩
    have hb0 := hbnn (p.1.2 - p.2.2)
    by_cases h0 : 0 ≤ cylS p.1 p.2 ∧ cylS p.1 p.2 ≤ l
    · exact Or.inl ⟨h1, h2, h0.1, h0.2⟩
    · right
      refine ⟨h1, h2, ?_⟩
      rcases hσ' with rfl | rfl
      · rw [not_and_or, not_le, not_le] at h0
        rcases h0 with h0 | h0
        · left; rw [abs_le]; constructor <;> linarith
        · right; rw [abs_le]; constructor <;> linarith
      · exact absurd ⟨by linarith, by linarith⟩ h0
  have hBA : B ⊆ A ∪ E := by
    rintro p ⟨h1, h2, h3, h4⟩
    have hb0 := hbnn (p.1.2 - p.2.2)
    rcases hσ' with rfl | rfl
    · exact Or.inl ⟨h1, h2, by linarith, by linarith⟩
    · by_cases h0 : cylB C₂ H η ε (p.1.2 - p.2.2) ≤ cylS p.1 p.2 ∧
          cylS p.1 p.2 ≤ l - cylB C₂ H η ε (p.1.2 - p.2.2)
      · exact Or.inl ⟨h1, h2, by linarith, by linarith⟩
      · right
        refine ⟨h1, h2, ?_⟩
        rw [not_and_or, not_le, not_le] at h0
        rcases h0 with h0 | h0
        · left; rw [abs_le]; constructor <;> linarith
        · right; rw [abs_le]; constructor <;> linarith
  have hfin : ∀ S : Set (Phase × Phase), (μ.prod μ) S ≠ ⊤ := fun S => measure_ne_top _ _
  have hEle : (μ.prod μ).real E ≤ Cr * r ^ 2 * C₂ * (H * η + ε * η) := by
    rw [Measure.real, Measure.prod_apply (cylEnds_measurableSet _ _ _ _ _ _ _)]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    calc ∫⁻ z, μ (Prod.mk z ⁻¹' E) ∂μ
        ≤ ∫⁻ _z, ENNReal.ofReal (Cr * r ^ 2 * C₂ * (H * η + ε * η)) ∂μ :=
          lintegral_mono fun z => hrow f φ hsol N hN t ht z (C₁ * η) C₂ H η ε r l
            (mul_pos hC₁ hη) hC₂.le hH.le hη.le hε.le hr
      _ = ENNReal.ofReal (Cr * r ^ 2 * C₂ * (H * η + ε * η)) := by simp
  have h1 : (μ.prod μ).real A ≤ (μ.prod μ).real B + (μ.prod μ).real E :=
    (measureReal_mono hAB (hfin _)).trans (measureReal_union_le _ _)
  have h2 : (μ.prod μ).real B ≤ (μ.prod μ).real A + (μ.prod μ).real E :=
    (measureReal_mono hBA (hfin _)).trans (measureReal_union_le _ _)
  show |(μ.prod μ).real A - (μ.prod μ).real B| ≤ _
  rw [abs_le]
  constructor <;> nlinarith

/-! ### One subinterval -/

/-- **One subinterval** (rev3 L2089-2104; B.6.4): for `N` with `C₂ d_* ≤ 1`, `(1 + C₂) ε ≤ 1`,
and `[t, t + l] ⊆ [0, T]`, `l ≤ H`:
`|m^σ(t, l) - π ε² ∫_t^{t+l} J_g| ≤ C ε² ((Hη + εη) + d_* · cylFlux W t l + l η⁴)`.

Proof: `r = ε(1 + σ C₂ d_*) ∈ [0, (1 + C₂) ε]`, `|r² - ε²| ≤ (2C₂ + C₂²) d_* ε²`; split
`m^σ - π ε² ∫ J⁰ = (m^σ - m^core) + (m^core - π r² ∫ J^{C₁η}) + π (r² - ε²) ∫ J^{C₁η}
+ π ε² (∫ J^{C₁η} - ∫ J⁰)` and apply `cylinder_trim`, `cylCore_transport`, `cylJ_bounds`,
`cylJ_slow`; `H, ε ≤ η ≤ d_*`. -/
theorem cylGeom_interval :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → C₂ * dStar β κ N ≤ 1 → (1 + C₂) * cutoffScale β N ≤ 1 →
    ∀ t l : ℝ, 0 ≤ t → 0 ≤ l → l ≤ visitStep β κ N → t + l ≤ T → ∀ σ ∈ ({1, -1} : Set ℝ),
      |cylPairProb (referenceDensity ϕ Cg W fin φ N) t
          (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N) l) -
        Real.pi * cutoffScale β N ^ 2 *
          ∫ s in Set.Icc t (t + l), cylJ (referenceDensity ϕ Cg W fin φ N) 0 s| ≤
      C * cutoffScale β N ^ 2 * ((visitStep β κ N * etaScale β N +
        cutoffScale β N * etaScale β N) + dStar β κ N * cylFlux W t l + l * etaScale β N ^ 4) := by
  intro ω T β c κ W n fin ϕ Cg hD C₁ C₂ hC₁ hC₂
  obtain ⟨CT, hCT, hT⟩ := cylCore_transport ω T β c κ W n fin ϕ Cg hD
  obtain ⟨CE, hCE, hE⟩ := cylinder_trim ω T β c κ W n fin ϕ Cg hD C₁ C₂ hC₁ hC₂
  obtain ⟨CS, hCS, hS⟩ := cylJ_slow ω T β c κ W n fin ϕ Cg hD
  obtain ⟨K₂, hK₂, hJ⟩ := cylJ_bounds ω T β c κ W n fin ϕ Cg hD
  obtain ⟨P0, -, hΦint, hΦnn, -⟩ := cylFlux_facts hD.datum hD.time_pos
  refine ⟨CE * (1 + C₂) ^ 2 + CT * (1 + C₂) ^ 2 * (2 + C₂) +
    Real.pi * (2 * C₂ + C₂ ^ 2) * K₂ + Real.pi * CS * C₁ ^ 4, by positivity,
    fun f φ hsol N hN hdC hεC t l ht hl hlH htl σ hσ => ?_⟩
  obtain ⟨hε, hη, hd, hH, hεη2, hη1, hHη, hηd, hd1, hHηd⟩ :=
    cylKin_scales hD.beta_mem hD.kappa_mem (by omega : 1 ≤ N)
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set H := visitStep β κ N with hHdef
  set η := etaScale β N with hηdef
  set ε := cutoffScale β N with hεdef
  set d := dStar β κ N with hddef
  have hεη : ε ≤ η := hεη2.trans (by nlinarith)
  have hσ' : σ = 1 ∨ σ = -1 := by simpa using hσ
  set r := ε + σ * (C₂ * H * η) with hrdef
  have hrε : r = ε * (1 + σ * (C₂ * d)) := by
    rw [hrdef, show C₂ * H * η = C₂ * (H * η) by ring, hHηd]; ring
  have hr0 : 0 ≤ r := by
    rw [hrε]; rcases hσ' with rfl | rfl
    · positivity
    · exact mul_nonneg hε.le (by linarith)
  have hεC₂d : 0 ≤ ε * (C₂ * d) := by positivity
  have hεC₂d1 : ε * (C₂ * d) ≤ ε * C₂ := by
    rw [show ε * C₂ = ε * (C₂ * 1) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd1 hC₂.le) hε.le
  have hrle : r ≤ (1 + C₂) * ε := by
    rw [hrε]; rcases hσ' with rfl | rfl
    · linarith
    · have : 0 ≤ ε * C₂ := by positivity
      linarith
  have hr1 : r ≤ 1 := hrle.trans hεC
  have hr2 : r ^ 2 ≤ (1 + C₂) ^ 2 * ε ^ 2 := by
    rw [show (1 + C₂) ^ 2 * ε ^ 2 = ((1 + C₂) * ε) ^ 2 by ring]
    exact pow_le_pow_left₀ hr0 hrle 2
  have hrsq : |r ^ 2 - ε ^ 2| ≤ (2 * C₂ + C₂ ^ 2) * d * ε ^ 2 := by
    have hd2 : d ^ 2 ≤ d := by nlinarith
    have hX : 0 ≤ ε ^ 2 * C₂ * d := by positivity
    have hY : 0 ≤ ε ^ 2 * C₂ ^ 2 * d ^ 2 := by positivity
    have hYd : ε ^ 2 * C₂ ^ 2 * d ^ 2 ≤ ε ^ 2 * C₂ ^ 2 * d :=
      mul_le_mul_of_nonneg_left hd2 (by positivity)
    have hb : (2 * C₂ + C₂ ^ 2) * d * ε ^ 2 = 2 * (ε ^ 2 * C₂ * d) + ε ^ 2 * C₂ ^ 2 * d := by ring
    rw [hrε, hb, abs_le]
    rcases hσ' with rfl | rfl
    · have e : (ε * (1 + 1 * (C₂ * d))) ^ 2 - ε ^ 2 =
          2 * (ε ^ 2 * C₂ * d) + ε ^ 2 * C₂ ^ 2 * d ^ 2 := by ring
      rw [e]; constructor <;> linarith
    · have e : (ε * (1 + -1 * (C₂ * d))) ^ 2 - ε ^ 2 =
          -(2 * (ε ^ 2 * C₂ * d)) + ε ^ 2 * C₂ ^ 2 * d ^ 2 := by ring
      rw [e]; constructor <;> linarith
  have htT : t ∈ Set.Icc (0 : ℝ) T := ⟨ht, by linarith⟩
  have hl1 : l ≤ 1 := hlH.trans (hHη.trans hη1)
  -- the four pieces
  have e1 := hE f φ hsol N hN t htT l σ hσ hr0
  have e2 := hT f φ hsol N hN t l r (C₁ * η) ht hl hl1 htl hr0 hr1 (mul_pos hC₁ hη)
  have e3 := (hJ f φ hsol N hN (C₁ * η)).2 t l ht hl htl
  have e4 := hS f φ hsol N hN t l (C₁ * η) ht hl htl (by positivity)
  have hF0 : 0 ≤ cylFlux W t l := setIntegral_nonneg measurableSet_Icc fun s _ => hΦnn s
  set m := cylPairProb g t (cylinderTest σ C₁ C₂ H η ε l) with hm
  set m0 := cylPairProb g t (cylCore (C₁ * η) r l) with hm0
  set Jc := ∫ s in Set.Icc t (t + l), cylJ g (C₁ * η) s with hJc
  set J0 := ∫ s in Set.Icc t (t + l), cylJ g 0 s with hJ0
  set F := cylFlux W t l with hFdef
  have hsplit : m - Real.pi * ε ^ 2 * J0 = (m - m0) + (m0 - Real.pi * r ^ 2 * Jc) +
      Real.pi * (r ^ 2 - ε ^ 2) * Jc + Real.pi * ε ^ 2 * (Jc - J0) := by ring
  have hX : 0 ≤ H * η + ε * η := by positivity
  have hY : 0 ≤ d * F := mul_nonneg hd.le hF0
  have hZ : 0 ≤ l * η ^ 4 := by positivity
  have b1 : |m - m0| ≤ CE * (1 + C₂) ^ 2 * ε ^ 2 * (H * η + ε * η) := by
    refine e1.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr2 hCE) hX) (by ring))
  have b2 : |m0 - Real.pi * r ^ 2 * Jc| ≤ CT * (1 + C₂) ^ 2 * (2 + C₂) * ε ^ 2 * (d * F) := by
    have h1 : (1 + C₂) * ε ≤ (1 + C₂) * d := mul_le_mul_of_nonneg_left (hεη.trans hηd) (by positivity)
    have hlr : l + r ≤ (2 + C₂) * d := by linarith
    refine e2.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left hr2 hCT) hlr (by positivity) (by positivity)) hF0) (by ring))
  have b3 : |Real.pi * (r ^ 2 - ε ^ 2) * Jc| ≤
      Real.pi * (2 * C₂ + C₂ ^ 2) * K₂ * ε ^ 2 * (d * F) := by
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    refine le_of_le_of_eq (mul_le_mul (mul_le_mul_of_nonneg_left hrsq Real.pi_pos.le) e3
      (abs_nonneg _) (by positivity)) (by ring)
  have b4 : |Real.pi * ε ^ 2 * (Jc - J0)| ≤ Real.pi * CS * C₁ ^ 4 * ε ^ 2 * (l * η ^ 4) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_left e4 (by positivity)) (by ring)
  rw [hsplit]
  calc _ ≤ |m - m0| + |m0 - Real.pi * r ^ 2 * Jc| + |Real.pi * (r ^ 2 - ε ^ 2) * Jc| +
        |Real.pi * ε ^ 2 * (Jc - J0)| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ CE * (1 + C₂) ^ 2 * ε ^ 2 * (H * η + ε * η) +
        CT * (1 + C₂) ^ 2 * (2 + C₂) * ε ^ 2 * (d * F) +
        Real.pi * (2 * C₂ + C₂ ^ 2) * K₂ * ε ^ 2 * (d * F) +
        Real.pi * CS * C₁ ^ 4 * ε ^ 2 * (l * η ^ 4) :=
        add_le_add (add_le_add (add_le_add b1 b2) b3) b4
    _ ≤ _ := by
        have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
        have a1 : 0 ≤ CE * (1 + C₂) ^ 2 := by positivity
        have a2 : 0 ≤ CT * (1 + C₂) ^ 2 * (2 + C₂) := by positivity
        have a3 : 0 ≤ Real.pi * (2 * C₂ + C₂ ^ 2) * K₂ := by positivity
        have a4 : 0 ≤ Real.pi * CS * C₁ ^ 4 := by positivity
        have q1 : CE * (1 + C₂) ^ 2 * ε ^ 2 * (H * η + ε * η) ≤
            CE * (1 + C₂) ^ 2 * ε ^ 2 * ((H * η + ε * η) + d * F + l * η ^ 4) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have q2 : CT * (1 + C₂) ^ 2 * (2 + C₂) * ε ^ 2 * (d * F) ≤
            CT * (1 + C₂) ^ 2 * (2 + C₂) * ε ^ 2 * ((H * η + ε * η) + d * F + l * η ^ 4) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have q3 : Real.pi * (2 * C₂ + C₂ ^ 2) * K₂ * ε ^ 2 * (d * F) ≤
            Real.pi * (2 * C₂ + C₂ ^ 2) * K₂ * ε ^ 2 *
              ((H * η + ε * η) + d * F + l * η ^ 4) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have q4 : Real.pi * CS * C₁ ^ 4 * ε ^ 2 * (l * η ^ 4) ≤
            Real.pi * CS * C₁ ^ 4 * ε ^ 2 * ((H * η + ε * η) + d * F + l * η ^ 4) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have e : (CE * (1 + C₂) ^ 2 + CT * (1 + C₂) ^ 2 * (2 + C₂) +
            Real.pi * (2 * C₂ + C₂ ^ 2) * K₂ + Real.pi * CS * C₁ ^ 4) * ε ^ 2 *
              ((H * η + ε * η) + d * F + l * η ^ 4) =
            CE * (1 + C₂) ^ 2 * ε ^ 2 * ((H * η + ε * η) + d * F + l * η ^ 4) +
            CT * (1 + C₂) ^ 2 * (2 + C₂) * ε ^ 2 * ((H * η + ε * η) + d * F + l * η ^ 4) +
            Real.pi * (2 * C₂ + C₂ ^ 2) * K₂ * ε ^ 2 *
              ((H * η + ε * η) + d * F + l * η ^ 4) +
            Real.pi * CS * C₁ ^ 4 * ε ^ 2 * ((H * η + ε * η) + d * F + l * η ^ 4) := by ring
        linarith

/-! ### Summation over the partition -/

/-- **The partition of `[a, b]`** (auxiliary; B.6.4): for `F` integrable on `[a, b]`,
`∑_{k < ⌈(b-a)/H⌉} ∫_{t_k}^{t_k + l_k} F = ∫_a^b F`. -/
theorem cylGeom_partition_integral {F : ℝ → ℝ} {a b H : ℝ} (hH : 0 < H) (hab : a ≤ b)
    (hF : IntegrableOn F (Set.Icc a b)) :
    ∑ k ∈ Finset.range ⌈(b - a) / H⌉₊, ∫ s in Set.Icc (partitionStart a H k)
      (partitionStart a H k + partitionLen a b H k), F s = ∫ s in Set.Icc a b, F s := by
  set e : ℕ → ℝ := fun k => min (a + k * H) b with he
  have he0 : e 0 = a := by simp [he, hab]
  have heK : e ⌈(b - a) / H⌉₊ = b := by
    simp only [he]
    apply min_eq_right
    have := Nat.le_ceil ((b - a) / H)
    rw [div_le_iff₀ hH] at this
    linarith
  have hmono : ∀ k : ℕ, e k ≤ e (k + 1) := by
    intro k
    simp only [he]
    push_cast
    exact min_le_min_right _ (by nlinarith)
  have hsub : ∀ k : ℕ, Set.uIcc (e k) (e (k + 1)) ⊆ Set.Icc a b := by
    intro k
    rw [Set.uIcc_of_le (hmono k)]
    apply Set.Icc_subset_Icc
    · simp only [he]
      exact le_min (by have : (0 : ℝ) ≤ k * H := by positivity
                       linarith) hab
    · simp only [he]
      exact min_le_right _ _
  have hstep : ∀ k < ⌈(b - a) / H⌉₊, partitionStart a H k = e k ∧
      partitionStart a H k + partitionLen a b H k = e (k + 1) := by
    intro k hk
    have h1 : (k : ℝ) < (b - a) / H := Nat.lt_ceil.mp hk
    rw [lt_div_iff₀ hH] at h1
    unfold partitionStart partitionLen
    simp only [he]
    push_cast
    refine ⟨(min_eq_left (by linarith)).symm, ?_⟩
    rcases le_total H (b - (a + k * H)) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]; ring
    · rw [min_eq_right h, min_eq_right (by linarith)]; ring
  rw [Finset.sum_congr rfl (g := fun k => ∫ s in e k..e (k + 1), F s)]
  · rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ => (hF.mono_set (hsub k)).intervalIntegrable), he0, heK,
      intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  · intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨h1, h2⟩ := hstep k hk
    rw [h2, h1, intervalIntegral.integral_of_le (hmono k), integral_Icc_eq_integral_Ioc]

/-- **`N` large** (auxiliary; B.6.2): for every `M` there is `N₀` with `M d_* ≤ 1` for
`N ≥ max(N₀, 1)` (`d_* ≤ L^{-c} → 0`). -/
theorem cylGeom_threshold {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) (M : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → M * dStar β κ N ≤ 1 := by
  obtain ⟨c, hc, hpar⟩ := visit_parameters hβ hκ
  have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(c / 42))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (|M| + 1))))
  refine ⟨N₀, fun N hN hN1 => ?_⟩
  have h1 := hN₀ N hN
  have h2 := (hpar N hN1).2.1
  rw [visitPar_L N (-c), neg_div] at h2
  have hd0 : 0 ≤ dStar β κ N := by
    rw [visitPar_dStar β κ hN1]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h3 : dStar β κ N ≤ 1 / (|M| + 1) := h2.trans h1.le
  calc M * dStar β κ N ≤ |M| * dStar β κ N := mul_le_mul_of_nonneg_right (le_abs_self _) hd0
    _ ≤ |M| * (1 / (|M| + 1)) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        linarith

/-- **The sum for `N` large** (rev3 L2089-2111; B.6.4): there is `N₀` such that for `N ≥ N₀`,
`|∑_k m_k^σ - π ε² ∫_a^b J⁰_g| ≤ C ε² d_*`.

Proof: `cylGeom_interval` on each subinterval (`C₂ d_* ≤ 1`, `(1 + C₂) ε ≤ 1` by
`cylGeom_threshold`), `∫_a^b = ∑_k ∫_{t_k}^{t_k + l_k}` (`cylGeom_partition_integral`), and
`K (Hη + εη) ≤ 2 (2h₀ + 1) d_*` (`K H ≤ 2h₀ + 1`, `εη/H = η²/d_* ≤ η ≤ d_*`),
`∑_k cylFlux ≤ P₀`, `∑_k l_k η⁴ ≤ (2h₀ + 1) d_*`. -/
theorem cylGeom_large :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₁ C₂ h₀ : ℝ, 0 < C₁ → 0 < C₂ → 0 < h₀ →
    ∃ N₀ : ℕ, ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → N₀ ≤ N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ 2 * h₀ →
    ∀ σ ∈ ({1, -1} : Set ℝ),
      |(∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
          cylPairProb (referenceDensity ϕ Cg W fin φ N) (partitionStart a (visitStep β κ N) k)
            (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
              (partitionLen a b (visitStep β κ N) k))) -
        Real.pi * cutoffScale β N ^ 2 *
          ∫ t in Set.Icc a b, cylJ (referenceDensity ϕ Cg W fin φ N) 0 t| ≤
      C * cutoffScale β N ^ 2 * dStar β κ N := by
  intro ω T β c κ W n fin ϕ Cg hD C₁ C₂ h₀ hC₁ hC₂ hh₀
  obtain ⟨CI, hCI, hI⟩ := cylGeom_interval ω T β c κ W n fin ϕ Cg hD C₁ C₂ hC₁ hC₂
  obtain ⟨N₀, hN₀⟩ := cylGeom_threshold hD.beta_mem hD.kappa_mem (C₂ + 1)
  obtain ⟨P0, hP0, hΦint, hΦnn, hP0b⟩ := cylFlux_facts hD.datum hD.time_pos
  obtain ⟨K₂, -, hJ⟩ := cylJ_bounds ω T β c κ W n fin ϕ Cg hD
  refine ⟨N₀, CI * (3 * (2 * h₀ + 1) + P0),
    fun f φ hsol N hN hN₀N a b ha hab hb hlen σ hσ => ?_⟩
  obtain ⟨hε, hη, hd, hH, hεη2, hη1, hHη, hηd, hd1, hHηd⟩ :=
    cylKin_scales hD.beta_mem hD.kappa_mem (by omega : 1 ≤ N)
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set H := visitStep β κ N with hHdef
  set η := etaScale β N with hηdef
  set ε := cutoffScale β N with hεdef
  set d := dStar β κ N with hddef
  have hεη : ε ≤ η := hεη2.trans (by nlinarith)
  have hdC := hN₀ N hN₀N (by omega)
  have hdC' : C₂ * d ≤ 1 := by nlinarith
  have hεC : (1 + C₂) * ε ≤ 1 := by
    have : (1 + C₂) * ε ≤ (1 + C₂) * d :=
      mul_le_mul_of_nonneg_left (hεη.trans hηd) (by positivity)
    linarith
  set K := ⌈(b - a) / H⌉₊ with hKdef
  have hJint : IntegrableOn (fun s => cylJ g 0 s) (Set.Icc a b) :=
    (hJ f φ hsol N hN 0).1.mono_set (Set.Icc_subset_Icc ha hb)
  have hsplitJ := cylGeom_partition_integral hH hab hJint
  have hΦab : IntegrableOn (fun s => ∫ q : Pos × Pos × Pos, visitFluxFree W s q) (Set.Icc a b) :=
    hΦint.mono_set (Set.Icc_subset_Icc ha hb)
  have hsplitΦ := cylGeom_partition_integral hH hab hΦab
  set X := H * η + ε * η with hX
  set Fk : ℕ → ℝ := fun k => cylFlux W (partitionStart a H k) (partitionLen a b H k) with hFk
  set lk : ℕ → ℝ := fun k => partitionLen a b H k with hlk
  have hk : ∀ k ∈ Finset.range K,
      |cylPairProb g (partitionStart a H k) (cylinderTest σ C₁ C₂ H η ε (partitionLen a b H k)) -
        Real.pi * ε ^ 2 * ∫ s in Set.Icc (partitionStart a H k)
          (partitionStart a H k + partitionLen a b H k), cylJ g 0 s| ≤
        CI * ε ^ 2 * (X + d * Fk k + lk k * η ^ 4) := by
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨h1, h2, h3, h4⟩ := cylKin_part hH hk
    exact hI f φ hsol N hN hdC' hεC (partitionStart a H k) (partitionLen a b H k)
      (by unfold partitionStart; linarith) h2 h3 (by unfold partitionStart partitionLen; linarith)
      σ hσ
  rw [← hsplitJ, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hk).trans ?_)
  have hsum : ∑ k ∈ Finset.range K, CI * ε ^ 2 * (X + d * Fk k + lk k * η ^ 4) =
      CI * ε ^ 2 * (K * X + d * ∑ k ∈ Finset.range K, Fk k +
        (∑ k ∈ Finset.range K, lk k) * η ^ 4) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum]
  -- the three sums
  have hKH : (K : ℝ) * H ≤ 2 * h₀ + 1 := by
    have h1 : (K : ℝ) < (b - a) / H + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith) hH.le)
    have h2 : (K : ℝ) * H < ((b - a) / H + 1) * H := mul_lt_mul_of_pos_right h1 hH
    have h3 : ((b - a) / H + 1) * H = b - a + H := by field_simp
    linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hS1 : (K : ℝ) * X ≤ 2 * (2 * h₀ + 1) * d := by
    have a1 : (K : ℝ) * (H * η) ≤ (2 * h₀ + 1) * d := by
      calc (K : ℝ) * (H * η) = (K * H) * η := by ring
        _ ≤ (2 * h₀ + 1) * η := mul_le_mul_of_nonneg_right hKH hη.le
        _ ≤ (2 * h₀ + 1) * d := mul_le_mul_of_nonneg_left hηd (by positivity)
    have a2 : (K : ℝ) * (ε * η) ≤ (2 * h₀ + 1) * d := by
      have e : (K : ℝ) * (ε * η) * d = (K * H) * η * η := by
        rw [show (K : ℝ) * H * η * η = K * (H * η) * η by ring, hHηd]; ring
      have b1 : (K * H) * η * η ≤ (2 * h₀ + 1) * d * d := by
        calc (K * H) * η * η ≤ (2 * h₀ + 1) * η * η := by
              have := mul_le_mul_of_nonneg_right hKH hη.le
              exact mul_le_mul_of_nonneg_right this hη.le
          _ ≤ (2 * h₀ + 1) * d * d := by
              have h1 : (2 * h₀ + 1) * η ≤ (2 * h₀ + 1) * d :=
                mul_le_mul_of_nonneg_left hηd (by positivity)
              exact mul_le_mul h1 hηd hη.le (by positivity)
      exact le_of_mul_le_mul_right (by rw [e]; exact b1) hd
    rw [hX, mul_add]
    linarith
  have hS2 : ∑ k ∈ Finset.range K, Fk k ≤ P0 := by
    have : ∑ k ∈ Finset.range K, Fk k = ∫ s in Set.Icc a b,
        ∫ q : Pos × Pos × Pos, visitFluxFree W s q := hsplitΦ
    rw [this]
    exact hP0b a b ha hb
  have hS3 : (∑ k ∈ Finset.range K, lk k) * η ^ 4 ≤ (2 * h₀ + 1) * d := by
    have h1 : ∑ k ∈ Finset.range K, lk k ≤ K * H := by
      have : ∑ k ∈ Finset.range K, lk k ≤ ∑ _k ∈ Finset.range K, H :=
        Finset.sum_le_sum fun k _ => min_le_left _ _
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      exact this
    have h2 : 0 ≤ ∑ k ∈ Finset.range K, lk k := Finset.sum_nonneg fun k hk => by
      rw [Finset.mem_range] at hk
      exact (cylKin_part hH hk).2.1
    have h4 : η ^ 4 ≤ d := by
      have : η ^ 4 ≤ η := by
        calc η ^ 4 = η * η ^ 3 := by ring
          _ ≤ η * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hη.le hη1) hη.le
          _ = η := mul_one η
      linarith
    calc (∑ k ∈ Finset.range K, lk k) * η ^ 4 ≤ (K * H) * η ^ 4 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (2 * h₀ + 1) * d := mul_le_mul hKH h4 (by positivity) (by positivity)
  have hε2 : 0 ≤ CI * ε ^ 2 := by positivity
  have htot : (K : ℝ) * X + d * ∑ k ∈ Finset.range K, Fk k +
      (∑ k ∈ Finset.range K, lk k) * η ^ 4 ≤ (3 * (2 * h₀ + 1) + P0) * d := by
    have : d * ∑ k ∈ Finset.range K, Fk k ≤ d * P0 := mul_le_mul_of_nonneg_left hS2 hd.le
    nlinarith
  calc CI * ε ^ 2 * ((K : ℝ) * X + d * ∑ k ∈ Finset.range K, Fk k +
        (∑ k ∈ Finset.range K, lk k) * η ^ 4) ≤ CI * ε ^ 2 * ((3 * (2 * h₀ + 1) + P0) * d) :=
        mul_le_mul_of_nonneg_left htot hε2
    _ = _ := by ring

/-- **The sum for `N` bounded** (auxiliary; B.6.4): for `2 ≤ N ≤ N₀` the bound holds crudely:
`m_k ≤ 1`, `K ≤ (2h₀ + 1)/H`, `|∫_a^b J⁰_g| ≤ K₂ P₀`, and `ε, d_*, H` are bounded below by
powers of `N₀`. -/
theorem cylGeom_small :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₁ C₂ h₀ : ℝ, 0 < h₀ → ∀ N₀ : ℕ, ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → N ≤ N₀ → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ 2 * h₀ →
    ∀ σ ∈ ({1, -1} : Set ℝ),
      |(∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
          cylPairProb (referenceDensity ϕ Cg W fin φ N) (partitionStart a (visitStep β κ N) k)
            (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
              (partitionLen a b (visitStep β κ N) k))) -
        Real.pi * cutoffScale β N ^ 2 *
          ∫ t in Set.Icc a b, cylJ (referenceDensity ϕ Cg W fin φ N) 0 t| ≤
      C * cutoffScale β N ^ 2 * dStar β κ N := by
  intro ω T β c κ W n fin ϕ Cg hD C₁ C₂ h₀ hh₀ N₀
  obtain ⟨Kr, -, hb⟩ := visitRef_bounds ω T β c κ W n fin ϕ Cg hD
  obtain ⟨K₂, hK₂, hJ⟩ := cylJ_bounds ω T β c κ W n fin ϕ Cg hD
  obtain ⟨P0, hP0, -, hΦnn, hP0b⟩ := cylFlux_facts hD.datum hD.time_pos
  obtain ⟨hβ1, hβ2⟩ := hD.beta_mem
  obtain ⟨hκ1, hκ2⟩ := hD.kappa_mem
  set ed : ℝ := -deltaBeta β + 10 * κ / 126 with hed
  have hed0 : ed ≤ 0 := by
    have hα2 : alphaBeta β ≤ 124 / 1000 := by
      unfold alphaBeta; apply max_le <;> linarith
    rw [hed]; unfold deltaBeta; linarith
  set M : ℝ := max (N₀ : ℝ) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  set ε₀ : ℝ := M ^ (-β) with hε₀
  set d₀ : ℝ := M ^ ed with hd₀
  have hε₀0 : 0 < ε₀ := Real.rpow_pos_of_pos (by linarith) _
  have hd₀0 : 0 < d₀ := Real.rpow_pos_of_pos (by linarith) _
  set B : ℝ := (2 * h₀ + 1) / (d₀ * ε₀) + Real.pi * K₂ * P0 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B / (ε₀ ^ 2 * d₀), fun f φ hsol N hN hNN₀ a b ha hab hb' hlen σ hσ => ?_⟩
  obtain ⟨hε, hη, hd, hH, hεη2, hη1, hHη, hηd, hd1, hHηd⟩ :=
    cylKin_scales hD.beta_mem hD.kappa_mem (by omega : 1 ≤ N)
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set H := visitStep β κ N with hHdef
  set η := etaScale β N with hηdef
  set ε := cutoffScale β N with hεdef
  set d := dStar β κ N with hddef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNM : (N : ℝ) ≤ M := le_max_of_le_left (by exact_mod_cast hNN₀)
  have hεε₀ : ε₀ ≤ ε := by
    rw [hε₀, hεdef, visitPar_eps]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hNM (by linarith)
  have hdd₀ : d₀ ≤ d := by
    rw [hd₀, hddef, dStar_eq_rpow β κ (by omega : 1 ≤ N)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hNM hed0
  have hε1 : ε ≤ 1 := hεη2.trans (by nlinarith)
  -- `H ≥ d₀ ε₀`
  have hHlow : d₀ * ε₀ ≤ H := by
    have e : H = d * ε / η := by rw [hHdef]; rfl
    rw [e, le_div_iff₀ hη]
    calc d₀ * ε₀ * η ≤ d₀ * ε₀ * 1 := mul_le_mul_of_nonneg_left hη1 (by positivity)
      _ = d₀ * ε₀ := mul_one _
      _ ≤ d * ε := mul_le_mul hdd₀ hεε₀ hε₀0.le hd.le
  set K := ⌈(b - a) / H⌉₊ with hKdef
  have hKle : (K : ℝ) ≤ (2 * h₀ + 1) / (d₀ * ε₀) := by
    have h1 : (K : ℝ) < (b - a) / H + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith) hH.le)
    have h2 : (b - a) / H + 1 ≤ (2 * h₀ + 1) / H := by
      rw [div_add_one hH.ne']
      exact div_le_div_of_nonneg_right (by linarith) hH.le
    have h3 : (2 * h₀ + 1) / H ≤ (2 * h₀ + 1) / (d₀ * ε₀) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hHlow
    linarith
  -- the sum of the probabilities
  have hm : ∀ k ∈ Finset.range K, 0 ≤ cylPairProb g (partitionStart a H k)
      (cylinderTest σ C₁ C₂ H η ε (partitionLen a b H k)) ∧
      cylPairProb g (partitionStart a H k)
        (cylinderTest σ C₁ C₂ H η ε (partitionLen a b H k)) ≤ 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨h1, -, -, h4⟩ := cylKin_part hH hk
    have hs : partitionStart a H k ∈ Set.Icc (0 : ℝ) T :=
      ⟨by unfold partitionStart; linarith, by
        unfold partitionStart; linarith [(cylKin_part hH hk).2.1]⟩
    have := (hb f φ hsol N hN _ hs).1
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range K, cylPairProb g (partitionStart a H k)
      (cylinderTest σ C₁ C₂ H η ε (partitionLen a b H k)) :=
    Finset.sum_nonneg fun k hk => (hm k hk).1
  have hsum1 : ∑ k ∈ Finset.range K, cylPairProb g (partitionStart a H k)
      (cylinderTest σ C₁ C₂ H η ε (partitionLen a b H k)) ≤ K := by
    have := Finset.sum_le_sum fun k hk => (hm k hk).2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    exact this
  -- the integral
  have hJab : |∫ t in Set.Icc a b, cylJ g 0 t| ≤ K₂ * P0 := by
    have h1 := (hJ f φ hsol N hN 0).2 a (b - a) ha (by linarith) (by linarith)
    rw [show a + (b - a) = b by ring] at h1
    have h2 : cylFlux W a (b - a) ≤ P0 := by
      unfold cylFlux
      rw [show a + (b - a) = b by ring]
      exact hP0b a b ha hb'
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK₂)
  have hπJ : |Real.pi * ε ^ 2 * ∫ t in Set.Icc a b, cylJ g 0 t| ≤ Real.pi * K₂ * P0 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    calc Real.pi * ε ^ 2 * |∫ t in Set.Icc a b, cylJ g 0 t| ≤ Real.pi * 1 * (K₂ * P0) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hε2 Real.pi_pos.le) hJab (abs_nonneg _)
            (by positivity)
      _ = Real.pi * K₂ * P0 := by ring
  have hlhs : |(∑ k ∈ Finset.range K, cylPairProb g (partitionStart a H k)
      (cylinderTest σ C₁ C₂ H η ε (partitionLen a b H k))) -
        Real.pi * ε ^ 2 * ∫ t in Set.Icc a b, cylJ g 0 t| ≤ B := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hsum0, hB]
    linarith
  refine hlhs.trans ?_
  have hlow : ε₀ ^ 2 * d₀ ≤ ε ^ 2 * d :=
    mul_le_mul (pow_le_pow_left₀ hε₀0.le hεε₀ 2) hdd₀ hd₀0.le (by positivity)
  have hpos : 0 < ε₀ ^ 2 * d₀ := by positivity
  calc B = B / (ε₀ ^ 2 * d₀) * (ε₀ ^ 2 * d₀) := by field_simp
    _ ≤ B / (ε₀ ^ 2 * d₀) * (ε ^ 2 * d) :=
        mul_le_mul_of_nonneg_left hlow (div_nonneg hB0 hpos.le)
    _ = _ := by ring

end CoulombCutoff
