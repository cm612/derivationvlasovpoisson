module

public import CoulombCutoff.Long.S5Paths.SlowDomAux
public import CoulombCutoff.Long.S5Paths.SlowDomScaleAux
public import CoulombCutoff.Long.S5Paths.PathsBootstrapExteriorAux
public import CoulombCutoff.Long.S5Paths.PathsBootstrapMotionAux
public import CoulombCutoff.Long.S5Paths.FarImpulseScaleAux

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The portion above the positional error scale is covered by the integral
term of the slow kernel. This comparison uses no very-slow exclusion. -/
theorem slowDom_far_of_stop {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hω : ω = 1 ∨ ω = -1)
    (hΦ : IsParticleFlow pd.Kε pd.Φ) (hφ : IsVlasovCharacteristic ω f pd.φ)
    (hχ : IsCutoffProfile pd.χ)
    {Lip B Cs ts a s H J b C₀ A : ℝ} (hL0 : 0 ≤ Lip) (hCs : 0 ≤ Cs)
    (hLip : ∀ t ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ t u z - pd.φ t u z'‖ ≤ Lip * ‖z - z'‖)
    (hcomp : ∀ t u r z, pd.φ t u (pd.φ u r z) = pd.φ t r z)
    (hstop : pd.BeforeStop B Cs ts Z₀) (hTs : ts ≤ pd.T)
    (ha : 0 ≤ a) (hs : s ∈ Set.Icc (0 : ℝ) (ts - a)) (hsJ : s ≤ J)
    (hJ : J ≤ max pd.T 1 * H) (hH : 0 < H) (hb : 0 < b) (hN : 0 < N)
    (hK : IsCutoffKernel ω (cutoffScale pd.β N) C₀ pd.Kε)
    (hAmin : 2 * (1 + 2 * Lip) * Cs * max pd.T 1 ≤ A)
    (j k : Fin N) (P : Set ℝ) (hP : MeasurableSet P)
    (hmask : ∀ r ∈ Set.Icc (0 : ℝ) s, r ∈ P →
      H * etaScale pd.β N ≤ ‖(pd.Φ (a+r) Z₀ j).1 - (pd.Φ (a+r) Z₀ k).1‖ ∧
        ‖(pd.Φ (a+r) Z₀ j).1 - (pd.Φ (a+r) Z₀ k).1‖ ≤ b) :
    let τ := H * etaScale pd.β N
    let Y (r : ℝ) := ‖refPos pd.φ a r (pd.Φ a Z₀ j) - refPos pd.φ a r (pd.Φ a Z₀ k)‖
    (∫ r in (0 : ℝ)..s, P.indicator (fun r =>
      pathsBootstrapAbsNear pd.χ pd.Kε b (pd.Φ (a+r) Z₀) j k) r) ≤
      ((N : ℝ)⁻¹ * (4 * max 1 |C₀|) * (2 + A)^2) *
        ∫ r in (0 : ℝ)..J, if τ ≤ b ∧ Y r ≤ (1 + A) * b then (τ + Y r) ^ (-(2 : ℝ)) else 0 := by
  classical
  dsimp only
  let η := etaScale pd.β N
  let τ := H * η
  let E := (1 + 2 * Lip) * (Cs * η)
  let X (r : ℝ) := (pd.Φ (a+r) Z₀ j).1 - (pd.Φ (a+r) Z₀ k).1
  let Y (r : ℝ) := ‖refPos pd.φ a r (pd.Φ a Z₀ j) - refPos pd.φ a r (pd.Φ a Z₀ k)‖
  let F (r : ℝ) := pathsBootstrapAbsNear pd.χ pd.Kε b (pd.Φ (a+r) Z₀) j k
  let M := (N : ℝ)⁻¹ * (4 * max 1 |C₀|)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hε : 0 < cutoffScale pd.β N := Real.rpow_pos_of_pos hn _
  have hη : 0 < η := by dsimp [η, etaScale, cutoffScale]; positivity
  have hτ : 0 < τ := mul_pos hH hη
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hA : 0 ≤ A := (by positivity : 0 ≤ 2 * (1 + 2 * Lip) * Cs * max pd.T 1).trans hAmin
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hx : Continuous X := by
    have hc (i : Fin N) : Continuous (fun r => pd.Φ (a+r) Z₀ i) :=
      continuous_iff_continuousAt.2 (fun r => ((hasDerivAt_pi.mp
        (hΦ.deriv Z₀ (a+r)) i).comp_const_add a r).continuousAt)
    exact (continuous_fst.comp (hc j)).sub (continuous_fst.comp (hc k))
  have hy : Continuous Y := by
    have hc (i : Fin N) : Continuous (fun r => refPos pd.φ a r (pd.Φ a Z₀ i)) :=
      continuous_iff_continuousAt.2 (fun r => (pathAux_refPos_hasDerivAt hφ a (pd.Φ a Z₀ i) r).continuousAt)
    exact ((hc j).sub (hc k)).norm
  obtain ⟨hg, _, hG⟩ := pathsBootstrap_near_kernel hω hχ hK hε hb
  have hf : Continuous F := continuous_const.mul (hg.comp hx).norm
  change (∫ r in (0 : ℝ)..s, P.indicator F r) ≤ (M * (2+A)^2) *
    ∫ r in (0 : ℝ)..J, if τ ≤ b ∧ Y r ≤ (1 + A) * b then (τ + Y r) ^ (-(2 : ℝ)) else 0
  refine slowDom_far_integral hε hτ hA hM hs.1 hsJ P (fun r => ‖X r‖) Y F
    (fun _ => norm_nonneg _) hy (partner_intervalIntegrable_indicator hf hP _ _) ?_
  intro r hr hrP
  obtain ⟨hl, hu⟩ := hmask r hr hrP
  have hr' : r ∈ Set.Icc (0 : ℝ) (ts-a) := ⟨hr.1, hr.2.trans hs.2⟩
  have hY := slowDom_reference_tube pd Z₀ j k (a := a) (s := r)
    (slowDom_position_error pd Z₀ hΦ hφ hL0 hLip hcomp hstop hTs ha hr' j)
    (slowDom_position_error pd Z₀ hΦ hφ hL0 hLip hcomp hstop hTs ha hr' k) (le_refl ‖X r‖)
  have he : 2 * E * r ≤ A * τ := by
    calc
      _ ≤ 2 * E * (max pd.T 1 * H) := mul_le_mul_of_nonneg_left (hr.2.trans (hsJ.trans hJ)) (by positivity)
      _ = (2 * (1 + 2 * Lip) * Cs * max pd.T 1) * τ := by dsimp [E, τ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAmin hτ.le
  refine ⟨hl, hu, hY.trans (add_le_add le_rfl he), ?_⟩
  exact (mul_le_mul_of_nonneg_left (hG (X r)) (inv_nonneg.mpr hn.le)).trans_eq (by dsimp only [M]; ring)

/-- For the probabilistic argument one may enlarge the very-slow exclusion independently
of the partner set. This eventual comparison is not the fixed-constant deterministic lemma. -/
theorem slowDom_eventual_widened
    {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {B Cs Δ Cc : ℝ} (hCs : 0 < Cs) (hΔ : 0 < Δ) (hCc : 1 ≤ Cc) :
    ∃ Kv Ck Cd : ℝ, 1 ≤ Kv ∧ 1 ≤ Ck ∧ 0 < Cd ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ Φ : ℝ → Config N → Config N,
    IsParticleFlow Kε Φ → ∀ U H a J ts : ℝ, IsPathScale (rangeOf β) N T Δ U H a J →
    a ≤ ts → ts ≤ T →
    ∀ Z₀ : Config N,
      let pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩
      pd.BeforeStop B Cs ts Z₀ → ∀ j k : Fin N, k ≠ j →
      ¬ pd.VerySlow Z₀ (Kv * Cc) U H a J j →
      pd.pairImpulseBelowV Z₀ U H a J ts j k ≤
        Cd * slowKernel φ β N a J H ((rangeOf β).Vcut N H U) ((rangeOf β).Sslow β N H U)
          ((rangeOf β).bsc N) Ck (Φ a Z₀ j) (Φ a Z₀ k) := by
  classical
  have hT := hD.T_pos
  have hω : ω = 1 ∨ ω = -1 := by simpa using hD.ω_mem
  obtain ⟨Lf, α, hBounds⟩ := vp_bounds_long ω hD.ω_mem T hT W n fin hD.datum
  let Λ := |Lf|
  let Lip := max Λ 1
  let Ee := (1 + 2 * Lip) * Cs
  let A := 2 * Ee * max T 1
  let Kv := 1 + A
  let Ck := max Kv (4 * Lip)
  let Cf := (4 * max 1 |C₀|) * (1 + Ck)^2
  let Cp := (⌈T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (16 * max 1 |C₀|) * (4 * Lip)
  let Cd := max Cf Cp
  let D := max (64 * Lip * (Cs + 1)) (4 * Lip * (2 * Ee + 1))
  have hΛ : 0 ≤ Λ := abs_nonneg _
  have hL : 1 ≤ Lip := le_max_right _ _
  have hL0 : 0 < Lip := by linarith
  have hEe : 0 ≤ Ee := by dsimp [Ee]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hKv : 1 ≤ Kv := le_add_of_nonneg_right hA
  have hCk : 1 ≤ Ck := hKv.trans (le_max_left _ _)
  have hCf : 0 < Cf := by dsimp [Cf]; positivity
  have hCd : 0 < Cd := hCf.trans_le (le_max_left _ _)
  have hCvKv : Kv ≤ Kv * Cc := le_mul_of_one_le_right (by linarith) hCc
  have hCv : 1 ≤ Kv * Cc := hKv.trans hCvKv
  obtain ⟨N₀, hN₀⟩ := slowDom_speed_margins hD.β_mem D
  refine ⟨Kv, Ck, Cd, hKv, hCk, hCd, N₀, ?_⟩
  intro f φ N Kε hS hN₀' Φ hΦ U H a J ts hs hats hts Z₀ pd hstop j k hjk hvs
  let V := (rangeOf β).Vcut N H U
  let S := (rangeOf β).Sslow β N H U
  let b := (rangeOf β).bsc N
  let η := etaScale β N
  let ε := cutoffScale β N
  let τ := H * η
  let t := min (a + J) ts
  let s := t - a
  let d := phaseDist (Φ a Z₀ j) (Φ a Z₀ k)
  let X (r : ℝ) := (Φ r Z₀ j).1 - (Φ r Z₀ k).1
  let v (r : ℝ) := ‖(Φ r Z₀ j).2 - (Φ r Z₀ k).2‖
  let Y (r : ℝ) := ‖refPos φ a r (Φ a Z₀ j) - refPos φ a r (Φ a Z₀ k)‖
  let F (r : ℝ) := pathsBootstrapAbsNear χ Kε b (Φ r Z₀) j k
  let Q : Set ℝ := {r | v r < V}
  let Qf : Set ℝ := {r | τ ≤ ‖X r‖ ∧ ‖X r‖ ≤ b ∧ v r < V}
  let Qn : Set ℝ := {r | ‖X r‖ < τ ∧ ‖X r‖ ≤ b ∧ v r < V}
  let BF := ∫ r in (0 : ℝ)..J, if τ ≤ b ∧ Y r ≤ Ck * b then (τ + Y r) ^ (-(2 : ℝ)) else 0
  let BN := if d ≤ Ck * V ∧ ∃ r ∈ Set.Icc (0 : ℝ) J, Y r ≤ Ck * τ
      then 1 / max S d else 0
  have hN := hS.two_le
  have hNp : 0 < N := by omega
  have hn : (0 : ℝ) < N := by exact_mod_cast hNp
  have hη : 0 < η := by dsimp [η, etaScale, cutoffScale]; positivity
  have hε : 0 < ε := Real.rpow_pos_of_pos hn _
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf
    split_ifs <;> simp
  obtain ⟨hH, -, -, -, -, -, -, -⟩ := scale_exponents hr hN hs
  have hτ : 0 < τ := mul_pos hH hη
  have ha := (secAux_scale_basic hs hH hΔ hT).1
  have hJ0 : 0 ≤ J := by
    rcases hs with ⟨-, -, rfl, -, -⟩ | ⟨-, -, -, -, hh, -, -⟩
    · exact hT.le
    · exact hh
  have hJH := multAux_LJ_le hs hH
  have hat : a ≤ t := le_min (le_add_of_nonneg_right hJ0) hats
  have htts : t ≤ ts := min_le_right _ _
  have hs₀ : s ∈ Set.Icc (0 : ℝ) (ts-a) :=
    ⟨sub_nonneg.mpr hat, sub_le_sub_right htts a⟩
  have hsJ : s ≤ J := by have hh : t ≤ a + J := min_le_left _ _; change t - a ≤ J; linarith
  obtain ⟨hεN, hεb, hbη, -, -, -, -, -, -, -, -⟩ := farImpulse_scale_data hD.β_mem hN
  have hb : 0 < b := hε.trans_le hεb
  have hS0 : 0 < S := mul_pos hη (Real.rpow_pos_of_pos (by linarith [one_lt_lScale hN]) _)
  have hV0 : 0 < V := (inv_pos.mpr hn).trans_le (partner_speed_scale_bounds hD.β_mem hN hs).2.2.2
  obtain ⟨hDS, hDV⟩ := hN₀ N hN₀' T Δ U H a J hs
  have hVB := hBounds f hS.sol hS.init φ hS.char
  have hLip : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ t u z - φ t u z'‖ ≤ Lip * ‖z - z'‖ := by
    intro t ht u hu z z'
    have hfl := hVB.flow_bounds t ht u hu
    have hd : Differentiable ℝ (φ t u) := hfl.1.differentiable (by norm_num)
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ t u) (s := Set.univ)
      (x := z') (y := z) (fun x _ => hd x) (fun x _ => (hfl.2 x).1) convex_univ
      (Set.mem_univ _) (Set.mem_univ _)
    refine h.trans ?_
    rw [norm_sub_rev z z']
    exact mul_le_mul_of_nonneg_right ((le_abs_self Lf).trans (le_max_left _ _)) (norm_nonneg _)
  have hfield : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Pos,
      ‖selfField ω f t x - selfField ω f t y‖ ≤ Λ * ‖x - y‖ := by
    intro t ht x y
    have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd : Differentiable ℝ (selfField ω f t) :=
      (hVB.field_contDiff t hmem).differentiable (by norm_num)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := selfField ω f t)
      (s := Set.univ) (C := Λ) (fun x _ => hd x)
      (fun x _ => (hVB.fderiv_field_le t hmem x).trans (le_abs_self Lf))
      convex_univ (Set.mem_univ _) (Set.mem_univ _)
  have hcomp : ∀ t u r z, φ t u (φ u r z) = φ t r z :=
    IsVlasovCharacteristic.comp hω hS.sol hS.char
  have hc (i : Fin N) : Continuous (fun r => Φ r Z₀ i) :=
    continuous_iff_continuousAt.2 (fun r => (hasDerivAt_pi.mp (hΦ.deriv Z₀ r) i).continuousAt)
  have hx : Continuous X := (continuous_fst.comp (hc j)).sub (continuous_fst.comp (hc k))
  have hv : Continuous v := ((continuous_snd.comp (hc j)).sub (continuous_snd.comp (hc k))).norm
  obtain ⟨hG, _, _⟩ := pathsBootstrap_near_kernel hω hD.profile hS.kernel hε hb
  have hf : Continuous F := continuous_const.mul (hG.comp hx).norm
  have hmF : MeasurableSet Qf := (measurableSet_le measurable_const hx.norm.measurable).inter
    ((measurableSet_le hx.norm.measurable measurable_const).inter
      (measurableSet_lt hv.measurable measurable_const))
  have hmN : MeasurableSet Qn := (measurableSet_lt hx.norm.measurable measurable_const).inter
    ((measurableSet_le hx.norm.measurable measurable_const).inter
      (measurableSet_lt hv.measurable measurable_const))
  have hsplit : (∫ r in a..t, Q.indicator F r) =
      (∫ r in a..t, Qf.indicator F r) + ∫ r in a..t, Qn.indicator F r := by
    rw [← intervalIntegral.integral_add (partner_intervalIntegrable_indicator hf hmF _ _)
      (partner_intervalIntegrable_indicator hf hmN _ _)]
    apply intervalIntegral.integral_congr
    intro r _
    change Q.indicator F r = Qf.indicator F r + Qn.indicator F r
    by_cases hq : r ∈ Q
    · by_cases hb' : ‖X r‖ ≤ b
      · rcases lt_or_ge ‖X r‖ τ with hlt | hle
        · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (show r ∈ Qn from ⟨hlt, hb', hq⟩),
            Set.indicator_of_notMem (show r ∉ Qf from fun h => hlt.not_ge h.1), zero_add]
        · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (show r ∈ Qf from ⟨hle, hb', hq⟩),
            Set.indicator_of_notMem (show r ∉ Qn from fun h => h.1.not_ge hle), add_zero]
      · have hz := (partnerNearForce_bounds hD.profile (Kε := Kε) hb (X r)).2
          (le_of_lt (lt_of_not_ge hb'))
        rw [Set.indicator_of_mem hq,
          Set.indicator_of_notMem (show r ∉ Qf from fun h => hb' h.2.1),
          Set.indicator_of_notMem (show r ∉ Qn from fun h => hb' h.2.1)]
        simp [F, pathsBootstrapAbsNear, X, hz]
    · rw [Set.indicator_of_notMem hq,
        Set.indicator_of_notMem (show r ∉ Qf from fun h => hq h.2.2),
        Set.indicator_of_notMem (show r ∉ Qn from fun h => hq h.2.2), add_zero]
  have hfar' : (∫ r in a..t, Qf.indicator F r) ≤ Cf * ((N : ℝ)⁻¹ * BF) := by
    let P := (fun r : ℝ => a + r) ⁻¹' Qf
    have hm : MeasurableSet P := hmF.preimage (measurable_const.add measurable_id)
    have hmask (r : ℝ) (_hr : r ∈ Set.Icc (0 : ℝ) s) (hp : r ∈ P) :
        τ ≤ ‖X (a+r)‖ ∧ ‖X (a+r)‖ ≤ b := ⟨hp.1, hp.2.1⟩
    have hAmin : 2 * (1 + 2 * Lip) * Cs * max T 1 ≤ Ck - 1 := by
      have hh := le_max_left Kv (4 * Lip)
      dsimp [Kv, A, Ee, Ck] at *
      linarith only [hh]
    have h := slowDom_far_of_stop pd Z₀ hω hΦ hS.char hD.profile hL0.le hCs.le hLip hcomp
      hstop hts ha hs₀ hsJ hJH hH hb hNp hS.kernel hAmin j k P hm hmask
    have htrans : (∫ r in (0 : ℝ)..s, P.indicator (fun r => F (a+r)) r) =
        ∫ r in a..t, Qf.indicator F r := by
      calc
        _ = ∫ r in (0 : ℝ)..s, (Qf.indicator F) (a+r) := by
          apply intervalIntegral.integral_congr
          intro r _
          change P.indicator (fun r => F (a+r)) r = Qf.indicator F (a+r)
          by_cases hp : r ∈ P
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show a+r ∈ Qf from hp)]
          · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show a+r ∉ Qf from hp)]
        _ = _ := by rw [intervalIntegral.integral_comp_add_left, add_zero, show a+s=t by dsimp [s]; ring]
    have heq : 1 + (Ck - 1) = Ck := by ring
    change (∫ r in (0 : ℝ)..s, P.indicator (fun r => F (a+r)) r) ≤ _ at h
    rw [htrans, heq] at h
    exact h.trans_eq (by change _ * (2 + (Ck - 1))^2 * BF = _; dsimp only [Cf]; ring)
  have hBN : 0 ≤ BN := by dsimp [BN]; split <;> positivity
  have hnear' : (∫ r in a..t, Qn.indicator F r) ≤ Cp * (η^2 * BN) := by
    by_cases hex : ∃ r ∈ Set.Icc a t, r ∈ Qn
    · obtain ⟨r₀, hr₀, hq₀⟩ := hex
      let s₀ := r₀ - a
      have hs₀bound := hs₀
      have hs₀ : s₀ ∈ Set.Icc (0 : ℝ) s := ⟨sub_nonneg.mpr hr₀.1, sub_le_sub_right hr₀.2 a⟩
      have hrEq : a + s₀ = r₀ := by dsimp [s₀]; ring
      have hY := slowDom_reference_tube pd Z₀ j k (a := a) (s := s₀)
        (slowDom_position_error pd Z₀ hΦ hS.char hL0.le hLip hcomp hstop hts ha
          ⟨hs₀.1, hs₀.2.trans hs₀bound.2⟩ j)
        (slowDom_position_error pd Z₀ hΦ hS.char hL0.le hLip hcomp hstop hts ha
          ⟨hs₀.1, hs₀.2.trans hs₀bound.2⟩ k)
        (show ‖(Φ (a+s₀) Z₀ j).1 - (Φ (a+s₀) Z₀ k).1‖ ≤ τ from by rw [hrEq]; exact hq₀.1.le)
      have hrJ : s₀ ≤ max T 1 * H := hs₀.2.trans (hsJ.trans hJH)
      have hAy : Y s₀ ≤ Kv * τ := by
        change Y s₀ ≤ τ + 2 * ((1+2*Lip)*(Cs*η)) * s₀ at hY
        calc
          _ ≤ _ := hY
          _ ≤ τ + 2 * ((1+2*Lip)*(Cs*η)) * (max T 1 * H) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hrJ (by positivity))
          _ = _ := by dsimp [Kv, A, Ee, τ]; ring
      have hds : Kv * Cc * S < d := by
        apply lt_of_not_ge
        intro hd
        exact hvs ⟨k, hjk, hd, s₀, ⟨hs₀.1, hs₀.2.trans hsJ⟩,
          (hAy.trans (mul_le_mul_of_nonneg_right hCvKv hτ.le)).trans_eq (by
            dsimp [τ, η, pd]; ring)⟩
      have hSd : S ≤ d := (le_mul_of_one_le_left hS0.le hCv).trans hds.le
      have he (r : ℝ) (hr : r ∈ Set.Icc a t) (u : Fin N) :
          phaseDist (Φ r Z₀ u) (φ r a (Φ a Z₀ u)) ≤ Ee * η := by
        have h := multAux_stab hLip hL0.le hcomp (fun r hr u => (hstop r hr).2 u) hts ha hr.1
          (hr.2.trans htts) u
        exact h.trans_eq (by dsimp only [Ee, η]; ring)
      have hsmall : 4 * Lip * (2 * (Ee * η) + b) ≤ d := by
        calc
          _ ≤ 4 * Lip * (2 * (Ee * η) + η) := by gcongr
          _ = (4 * Lip * (2 * Ee + 1)) * η := by ring
          _ ≤ D * η := mul_le_mul_of_nonneg_right (le_max_right _ _) hη.le
          _ ≤ _ := hDS.trans hSd
      have hgeom (r : ℝ) (hr : r ∈ Set.Icc a t) (hx : ‖X r‖ ≤ b) :
          d / (4 * Lip) ≤ v r :=
        (farImpulse_contact_from_marks hL hLip hcomp hS.char.self ⟨ha, hats.trans hts⟩
          ⟨ha.trans hr.1, hr.2.trans (htts.trans hts)⟩ (mul_nonneg hEe hη.le) hb.le
          (he r hr j) (he r hr k) hx hsmall).1
      have hdV : d ≤ Ck * V := by
        have h := (div_le_iff₀ (by positivity : 0 < 4 * Lip)).1 (hgeom r₀ hr₀ hq₀.2.1)
        calc
          _ ≤ v r₀ * (4 * Lip) := h
          _ ≤ V * Ck := mul_le_mul hq₀.2.2.le (le_max_right _ _) (by positivity : 0 ≤ 4 * Lip) hV0.le
          _ = _ := mul_comm _ _
      have hBN' : BN = 1 / d := by
        dsimp [BN]
        rw [if_pos ⟨hdV, s₀, ⟨hs₀.1, hs₀.2.trans hsJ⟩, hAy.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ.le)⟩, max_eq_right hSd]
      let W := d / (4 * Lip)
      have hW : 0 < W := div_pos (hS0.trans_le hSd) (by positivity)
      have hWbig : 16 * (Cs + 1) * η ≤ W := by
        dsimp [W]
        rw [le_div_iff₀ (by positivity)]
        calc
          _ = (64 * Lip * (Cs+1)) * η := by ring
          _ ≤ D * η := mul_le_mul_of_nonneg_right (le_max_left _ _) hη.le
          _ ≤ _ := hDS.trans hSd
      have h := partnerPair_total_le pd Z₀ hS.sol hω hS.char hΦ hD.profile hΛ hL0.le hCs.le
        hLip hfield hstop (Set.Icc_subset_Icc ha htts) hts hat hS.kernel hε hb hW hNp
        hWbig hbη j k Qn (fun r hr hq => ⟨hq.2.1, hgeom r hr hq.2.1⟩)
        (partner_intervalIntegrable_indicator hf hmN _ _)
      have hCalc : (⌈T / partnerWindowLength Λ Lip⌉₊ : ℝ) *
          (16 * max 1 |C₀| / ((N : ℝ) * ε * W)) = Cp * (η^2 * (1/d)) := by
        have hηsq : η ^ 2 = ((N : ℝ) * ε)⁻¹ := partner_eta_sq hNp
        rw [hηsq]
        dsimp only [Cp, W]
        field_simp [hn.ne', hε.ne', hL0.ne', (hS0.trans_le hSd).ne'] <;> ring
      rw [hBN']
      exact h.trans_eq hCalc
    · have hzero : (∫ r in a..t, Qn.indicator F r) = 0 := by
        calc
          _ = ∫ r in a..t, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            rw [Set.uIcc_of_le hat]
            intro r hr
            exact Set.indicator_of_notMem (fun hr' => hex ⟨r, hr, hr'⟩) _
          _ = _ := by simp
      rw [hzero]
      dsimp [Cp]
      positivity
  have hBF : 0 ≤ BF := intervalIntegral.integral_nonneg hJ0 (fun r _ => by
    split <;> positivity)
  have hBF' : 0 ≤ (N : ℝ)⁻¹ * BF := by positivity
  have hBN' : 0 ≤ η^2 * BN := by positivity
  have heq : pd.pairImpulseBelowV Z₀ U H a J ts j k = ∫ r in a..t, Q.indicator F r := by
    unfold PathData.pairImpulseBelowV
    apply intervalIntegral.integral_congr
    intro r _
    change (if v r < V then F r else 0) = Q.indicator F r
    by_cases hh : v r < V
    · rw [ite_eq_left hh, Set.indicator_of_mem (show r ∈ Q from hh)]
    · rw [ite_eq_right hh, Set.indicator_of_notMem (show r ∉ Q from hh)]
  have heq' : slowKernel φ β N a J H V S b Ck (Φ a Z₀ j) (Φ a Z₀ k) =
        (N : ℝ)⁻¹ * BF + η^2 * BN := by
    simp only [slowKernel, BF, BN, τ, Y, d, η, mul_assoc, one_div]
  rw [heq, heq', hsplit, mul_add]
  exact add_le_add (hfar'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hBF'))
    (hnear'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hBN'))

end CoulombCutoff
