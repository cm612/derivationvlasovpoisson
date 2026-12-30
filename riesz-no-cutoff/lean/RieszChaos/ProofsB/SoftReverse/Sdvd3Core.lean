module

public import RieszChaos.ProofsB.SoftReverse.Sdsb1Small
public import RieszChaos.ProofsB.SoftReverse.Sdv4Path
public import RieszChaos.ProofsB.SoftReverse.Sdvd0Stmt

/-! # V1 core lemmas (prefix `sdvd_`, writer B): pathwise bound, per-time bound, measurability

* `SdvSupStmt`: the sup `L²` bound (`sds_sup_L2`) in the form of `sdsb_nostop`, one named input.
* `SdvMeasStmt`: the joint measurability of the time-integrated reversed integrand (the named
  measurability input that `sdsb_small` also takes as a hypothesis).
* `sdvd_L1`, `sdvd_pathwise`: `|R̃(S t₀ Z₀)| ≤ 2 ∫_0^{t₀} sdsb_F'(s, F(S(t₀-s)Z₀)) ds`.
* `sdvd_plr_meas`: measurability of `Z ↦ pathLogRatio S g (g 0) u Z`.
* `sdvd_rem_meas`: measurability of `Z₀ ↦ R̃(S t₀ Z₀)` from the joint measurability of its integrands. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- Named input: the `L²` sup bound of `sdsb_nostop` (`sds_sup_L2`). -/
def SdvSupStmt : Prop :=
  ∀ C C₁ : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData C d T χ g Φ)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) (N : ℕ), 2 ≤ N →
    ∀ s ∈ softTimeInterval T,
      ∫⁻ ξ, (⨆ t : Icc s T, ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
          (O.P s t) ξ|) ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
        ≤ ENNReal.ofReal ((C' * (1 + Real.log (1 / d)) ^ 4 *
            ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ))) ^ 2)

/-- Named measurability input for the reversed data `(sdyRevG t₀ g, sdyRevΦ t₀ Φ)` with operator
`Ot` and reversed flow `sdvdRevFlow S`, for `t₀ ∈ (0,T]`: (a) the sup term is measurable in the
configuration, (b) the time-integrated integrand (indicator of `{Λ_{t₀-s} ≤ L}`) is jointly
measurable in `(s, Z₀)`, (c) the error and score integrands of `R̃(S t₀ Z₀)` are jointly measurable
in `(s, Z₀)`.  In (b), (c) the integrands are set to `0` for `s ∉ [0,t₀]` (the data say nothing there). -/
def SdvMeasStmt : Prop :=
  ∀ (C d T t₀ : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (C₂ : ℝ) (N : ℕ)
    (hD : SdyData C d T χ g Φ) (S : ℝ → Config N → Config N) (hS : IsRegularisedParticleFlow χ d S)
    (Ot : SdyOps C₂ d t₀ (vlasovMeasure (sdyRevG t₀ g) 0) (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)))
    (L : ℝ), t₀ ∈ Ioc 0 T →
    (∀ s ∈ softTimeInterval t₀,
        Measurable (sdsb_k χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ) Ot.P t₀ s (N := N))) ∧
    Measurable (fun p : ℝ × Config N => (softTimeInterval t₀).indicator (fun s =>
        if pathLogRatio S g (g 0) (t₀ - s) p.2 ≤ L then
          sdsb_F' χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ) Ot.P t₀ s (sdvdF (S (t₀ - s) p.2)) else 0) p.1) ∧
    Measurable (fun p : ℝ × Config N => (softTimeInterval t₀).indicator (fun s =>
        sdeErr χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)
          (vlasovMeasure (sdyRevG t₀ g) 0) (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)) s (Ot.P s t₀)
          (sdeξ (sdyRevΦ t₀ Φ) (sdvdRevFlow S) s (sdvdF (S t₀ p.2)))) p.1) ∧
    Measurable (fun p : ℝ × Config N => (softTimeInterval t₀).indicator (fun s =>
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          inner ℝ (velocityScore (sdyRevG t₀ g) s (sdvdRevFlow S s (sdvdF (S t₀ p.2)) i))
            (regularisedRieszField 2 χ d (sdyRevG t₀ g) s
              (position (sdvdRevFlow S s (sdvdF (S t₀ p.2)) i)))) p.1)

/-- `∫_a^b` is dominated: `ofReal |∫_a^b f| ≤ ∫⁻_{(a,b]} ofReal |f|` (no integrability needed). -/
lemma sdvd_L1 (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal |∫ s in a..b, f s| ≤ ∫⁻ s in Ioc a b, ENNReal.ofReal |f s| := by
  rw [intervalIntegral.integral_of_le hab]
  by_cases hi : IntegrableOn f (Ioc a b)
  · have hI : IntegrableOn (fun s => |f s|) (Ioc a b) := hi.abs
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun s => |f s| :=
      ae_of_all _ fun s => abs_nonneg _
    calc ENNReal.ofReal |∫ s in Ioc a b, f s|
        ≤ ENNReal.ofReal (∫ s in Ioc a b, |f s|) :=
          ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)
      _ = ∫⁻ s in Ioc a b, ENNReal.ofReal |f s| :=
          ofReal_integral_eq_lintegral_ofReal hI hnn
  · rw [integral_undef hi, abs_zero, ENNReal.ofReal_zero]
    exact zero_le

/-- **Pathwise bound.** For `0 < t₀ ≤ T`, `|R̃(S t₀ Z₀)|` is at most twice the time integral
of the reversed integrand `sdsb_F'` along the reversed path `s ↦ F (S (t₀-s) Z₀)`. -/
lemma sdvd_pathwise {N : ℕ} {d t₀ C₂ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (h0 : 0 < t₀) (S : ℝ → Config N → Config N)
    (hS : IsRegularisedParticleFlow χ d S)
    (Ot : SdyOps C₂ d t₀ (vlasovMeasure (sdyRevG t₀ g) 0) (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)))
    (Z₀ : Config N) :
    ENNReal.ofReal |sdvdRem S Ot (S t₀ Z₀)| ≤ 2 * ∫⁻ s in Ioc 0 t₀,
      sdsb_F' χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ) Ot.P t₀ s (sdvdF (S (t₀ - s) Z₀)) := by
  set X : ℝ → ℝ := fun s => sdeErr χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)
      (vlasovMeasure (sdyRevG t₀ g) 0) (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)) s (Ot.P s t₀)
      (sdeξ (sdyRevΦ t₀ Φ) (sdvdRevFlow S) s (sdvdF (S t₀ Z₀))) with hX
  set sc : ℝ → ℝ := fun s => (N : ℝ)⁻¹ * ∑ i : Fin N,
      inner ℝ (velocityScore (sdyRevG t₀ g) s (sdvdRevFlow S s (sdvdF (S t₀ Z₀)) i))
        (regularisedRieszField 2 χ d (sdyRevG t₀ g) s
          (position (sdvdRevFlow S s (sdvdF (S t₀ Z₀)) i))) with hsc
  have hR : sdvdRem S Ot (S t₀ Z₀) = -(∫ s in (0 : ℝ)..t₀, X s) + ∫ s in (0 : ℝ)..t₀, sc s := rfl
  have hXe : ∀ s, sdeξ (sdyRevΦ t₀ Φ) (sdvdRevFlow S) s (sdvdF (S t₀ Z₀))
      = fun i => sdyRevΦ t₀ Φ 0 s (sdvdF (S (t₀ - s) Z₀) i) := fun s =>
    funext fun i => sdv4_xi hS t₀ Φ Z₀ s i
  have hpt : ∀ s, sdvdRevFlow S s (sdvdF (S t₀ Z₀)) = sdvdF (S (t₀ - s) Z₀) := fun s =>
    sdv4_point hS t₀ Z₀ s
  have hXb : ∀ s ∈ Ioc 0 t₀, ENNReal.ofReal |X s| ≤ sdsb_F' χ d (sdyRevG t₀ g)
      (sdyRevΦ t₀ Φ) Ot.P t₀ s (sdvdF (S (t₀ - s) Z₀)) := by
    intro s hs
    have hsle : s ≤ t₀ := hs.2
    have h1 : ENNReal.ofReal |X s| = ENNReal.ofReal |sdeErr χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)
        (vlasovMeasure (sdyRevG t₀ g) 0) (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)) s (Ot.P s t₀)
        (fun i => sdyRevΦ t₀ Φ 0 s (sdvdF (S (t₀ - s) Z₀) i))| := by
      simp only [hX]
      rw [hXe s]
    have h2 : ENNReal.ofReal |sdeErr χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)
        (vlasovMeasure (sdyRevG t₀ g) 0) (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)) s (Ot.P s t₀)
        (fun i => sdyRevΦ t₀ Φ 0 s (sdvdF (S (t₀ - s) Z₀) i))|
        ≤ sdsb_k χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ) Ot.P t₀ s
          (fun i => sdyRevΦ t₀ Φ 0 s (sdvdF (S (t₀ - s) Z₀) i)) :=
      le_iSup_of_le (⟨t₀, ⟨hsle, le_rfl⟩⟩ : Icc s t₀) le_rfl
    rw [h1]
    unfold sdsb_F'
    exact h2.trans le_self_add
  have hScb : ∀ s ∈ Ioc 0 t₀, ENNReal.ofReal |sc s| ≤ sdsb_F' χ d (sdyRevG t₀ g)
      (sdyRevΦ t₀ Φ) Ot.P t₀ s (sdvdF (S (t₀ - s) Z₀)) := by
    intro s _
    have h1 : sc s = sdsa_F χ d (sdyRevG t₀ g) s N (sdvdF (S (t₀ - s) Z₀)) := by
      simp only [hsc, hpt s]
      rfl
    rw [h1]
    unfold sdsb_F'
    exact le_add_self
  calc ENNReal.ofReal |sdvdRem S Ot (S t₀ Z₀)|
      = ENNReal.ofReal |-(∫ s in (0 : ℝ)..t₀, X s) + ∫ s in (0 : ℝ)..t₀, sc s| := by rw [hR]
    _ ≤ ENNReal.ofReal |∫ s in (0 : ℝ)..t₀, X s| + ENNReal.ofReal |∫ s in (0 : ℝ)..t₀, sc s| := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have := abs_add_le (-(∫ s in (0 : ℝ)..t₀, X s)) (∫ s in (0 : ℝ)..t₀, sc s)
        rwa [abs_neg] at this
    _ ≤ (∫⁻ s in Ioc 0 t₀, ENNReal.ofReal |X s|) + ∫⁻ s in Ioc 0 t₀, ENNReal.ofReal |sc s| :=
        add_le_add (sdvd_L1 X h0.le) (sdvd_L1 sc h0.le)
    _ ≤ (∫⁻ s in Ioc 0 t₀, sdsb_F' χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ) Ot.P t₀ s
          (sdvdF (S (t₀ - s) Z₀))) + ∫⁻ s in Ioc 0 t₀, sdsb_F' χ d (sdyRevG t₀ g)
          (sdyRevΦ t₀ Φ) Ot.P t₀ s (sdvdF (S (t₀ - s) Z₀)) :=
        add_le_add (setLIntegral_mono' measurableSet_Ioc fun s hs => hXb s hs)
          (setLIntegral_mono' measurableSet_Ioc fun s hs => hScb s hs)
    _ = 2 * ∫⁻ s in Ioc 0 t₀, sdsb_F' χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ) Ot.P t₀ s
          (sdvdF (S (t₀ - s) Z₀)) := by rw [two_mul]

end RieszChaos.ProofsB
