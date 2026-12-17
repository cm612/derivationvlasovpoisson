module

public import CoulombCutoff.Long.S2Law.VPBoundsLong
public import CoulombCutoff.Long.S1Intro.Defs
public import CoulombCutoff.Short.S1Intro.Occupation
public import CoulombCutoff.Infra.Probability.BernsteinRow

/-!
# The occupation condition `eq:occ` for the independent characteristics: tools (rev3 §2.2)

Tools for `occupation_prob_le` (rev3 L656-663, R3.2.6; node B.2.11): the independent
characteristics `Z̄_i(t) = φ_{t,0}(Z_i(0))` satisfy `eq:occ` (`OccupationCondition`)
simultaneously for `t ∈ [0, T]` outside an event of probability `O_D(N^{-D})`.

The route is the paper's ("centre doubled balls at one of their members on a time mesh, then use
the bounded phase density, conditional binomial tails and a union over labels and radii"):
* `occAux_rel_move`: with `|E| ≤ C_E`, between times `t` and `s`, `|t - s| ≤ h`, the relative
  velocity of two characteristics changes by `≤ 2 C_E h` and the relative position by
  `≤ (|Δv(t)| + 2 C_E h) h`;
* `integral_occKernel_le`: the `f_in dz`-mass of `φ_{t,0}^{-1}(B_ρ(x) × B_R(v))` is
  `≤ ‖f_in‖_∞ |B_1|² ρ³ R³` (Liouville: `φ_{t,0}` preserves Lebesgue measure);
* `occBad_le`: row Bernstein (`bernstein_row_conditional`, A.I6.2) for the cylinder kernel;
* `occAux_card_le`: a cylinder at time `t` with a member `j₀` is covered by the enlarged
  cylinder centred at `φ_{t_k,0}(Z_{j₀})` at the mesh time `t_k`;
* `occupation_prob_le_of_bounds`: the union bound over `N` centres, `Q N + 1` mesh times
  (step `T/(QN) ≲ η, L^{-5}`) and `2N + 1` radii `m/N` (so `r ≤ m/N ≤ 2r` for `r ≥ L^{-5} ≥ 1/N`).

Differs from the paper: the time mesh has step `T/(QN)` (not `η`) and the radii grid is `m/N`
(not dyadic), both polynomial in `N`; the density bound is `f_in ≤ F` transported by Liouville
(no use of `f_t` itself); the counting is with explicit constants.

Main declarations: `occAux_rel_move`, `occCylPairs`, `occKernel`, `integral_occKernel_le`,
`occBad`, `occBad_le`, `occAux_card_le`, `occupation_prob_le_of_bounds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-! ### Kinematics between mesh times -/

/-- Relative motion of two characteristics between times `t` and `s` with `|t - s| ≤ h`, under
`|E_τ| ≤ C_E` on `[0, T]`: the relative velocity moves by `< 2 C_E h` beyond its value at `t`,
the relative position by `≤ (|Δv(t)| + 2 C_E h) h` (mean value inequality). -/
theorem occAux_rel_move {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) {T CE : ℝ}
    (hE : ∀ τ ∈ Set.Icc 0 T, ∀ x, ‖selfField ω f τ x‖ ≤ CE) {s t h a b : ℝ}
    (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (hst : |t - s| ≤ h) (z z' : Phase)
    (hx : ‖(φ t 0 z').1 - (φ t 0 z).1‖ < a) (hv : ‖(φ t 0 z').2 - (φ t 0 z).2‖ < b) :
    ‖(φ s 0 z').2 - (φ s 0 z).2‖ < b + 2 * CE * h ∧
      ‖(φ s 0 z').1 - (φ s 0 z).1‖ < a + (b + 2 * CE * h) * h := by
  have hCE : 0 ≤ CE := (norm_nonneg _).trans (hE s hs 0)
  have hh : 0 ≤ h := (abs_nonneg _).trans hst
  set vr : ℝ → Pos := fun u => (φ u 0 z').2 - (φ u 0 z).2 with hvr
  set xr : ℝ → Pos := fun u => (φ u 0 z').1 - (φ u 0 z).1 with hxr
  have hvu : ∀ u ∈ Set.Icc 0 T, ‖vr u - vr t‖ ≤ 2 * CE * |u - t| := by
    intro u hu
    have h1 := char_snd_sub_le hφ hE ht hu 0 z'
    have h2 := char_snd_sub_le hφ hE ht hu 0 z
    have e : vr u - vr t = ((φ u 0 z').2 - (φ t 0 z').2) - ((φ u 0 z).2 - (φ t 0 z).2) := by
      simp only [hvr]; abel
    rw [e]
    calc _ ≤ ‖(φ u 0 z').2 - (φ t 0 z').2‖ + ‖(φ u 0 z).2 - (φ t 0 z).2‖ := norm_sub_le _ _
      _ ≤ CE * |u - t| + CE * |u - t| := add_le_add h1 h2
      _ = 2 * CE * |u - t| := by ring
  have hI : Set.uIcc s t ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc hs ht
  have hbound : ∀ u ∈ Set.uIcc s t, ‖vr u‖ ≤ ‖vr t‖ + 2 * CE * h := by
    intro u hu
    have h1 := hvu u (hI hu)
    have h2 : |u - t| ≤ h := by
      have := Set.abs_sub_right_of_mem_uIcc hu
      rw [abs_sub_comm u t]
      exact this.trans hst
    have h3 : 2 * CE * |u - t| ≤ 2 * CE * h := by
      have : 0 ≤ 2 * CE := by linarith
      exact mul_le_mul_of_nonneg_left h2 this
    calc ‖vr u‖ ≤ ‖vr u - vr t‖ + ‖vr t‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by linarith
  refine ⟨?_, ?_⟩
  · have := hbound s Set.left_mem_uIcc
    change ‖vr s‖ < _
    change ‖vr t‖ < b at hv
    linarith
  · have hderiv : ∀ u, HasDerivAt xr (vr u) u := fun u => char_rel_hasDerivAt hφ z z' u
    have mv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := xr) (f' := vr)
      (s := Set.uIcc s t) (x := t) (y := s) (C := ‖vr t‖ + 2 * CE * h)
      (fun u _ => (hderiv u).hasDerivWithinAt) hbound (convex_uIcc s t) Set.right_mem_uIcc
      Set.left_mem_uIcc
    have hst' : ‖s - t‖ ≤ h := by rw [Real.norm_eq_abs, abs_sub_comm]; exact hst
    change ‖vr t‖ < b at hv
    change ‖xr t‖ < a at hx
    change ‖xr s‖ < _
    have hB : 0 ≤ ‖vr t‖ + 2 * CE * h := by positivity
    have h4 : (‖vr t‖ + 2 * CE * h) * ‖s - t‖ ≤ (b + 2 * CE * h) * h := by
      apply mul_le_mul (by linarith) hst' (norm_nonneg _) (by linarith)
    calc ‖xr s‖ ≤ ‖xr s - xr t‖ + ‖xr t‖ := norm_le_norm_sub_add _ _
      _ < _ := by linarith

/-! ### The cylinder kernel and its mass -/

/-- Pairs `(z, z')` whose images under `g` (in practice `φ_{t,0}`) are in the cylinder
`B_ρ × B_R` centred at `g z`. -/
def occCylPairs (g : Phase → Phase) (ρ R : ℝ) : Set (Phase × Phase) :=
  {p | ‖(g p.2).1 - (g p.1).1‖ < ρ ∧ ‖(g p.2).2 - (g p.1).2‖ < R}

/-- The cylinder kernel `k(z, z') = 1{g z' ∈ B_ρ((g z).1) × B_R((g z).2)}`. -/
noncomputable def occKernel (g : Phase → Phase) (ρ R : ℝ) (z z' : Phase) : ℝ :=
  (occCylPairs g ρ R).indicator 1 (z, z')

/-- The cylinder kernel takes values in `[0, 1]`. -/
theorem occKernel_mem (g : Phase → Phase) (ρ R : ℝ) (z z' : Phase) :
    occKernel g ρ R z z' ∈ Set.Icc (0 : ℝ) 1 := by
  unfold occKernel
  by_cases h : (z, z') ∈ occCylPairs g ρ R
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

/-- The cylinder kernel is `1` on its cylinder. -/
theorem occKernel_eq_one {g : Phase → Phase} {ρ R : ℝ} {z z' : Phase}
    (hx : ‖(g z').1 - (g z).1‖ < ρ) (hv : ‖(g z').2 - (g z).2‖ < R) :
    occKernel g ρ R z z' = 1 := by
  unfold occKernel
  have h : (z, z') ∈ occCylPairs g ρ R := ⟨hx, hv⟩
  simp [Set.indicator_of_mem h]

/-- The cylinder kernel is jointly measurable for continuous `g`. -/
theorem measurable_uncurry_occKernel {g : Phase → Phase} (hg : Continuous g) (ρ R : ℝ) :
    Measurable (Function.uncurry (occKernel g ρ R)) := by
  have h1 : Continuous fun p : Phase × Phase => ‖(g p.2).1 - (g p.1).1‖ :=
    ((continuous_fst.comp (hg.comp continuous_snd)).sub
      (continuous_fst.comp (hg.comp continuous_fst))).norm
  have h2 : Continuous fun p : Phase × Phase => ‖(g p.2).2 - (g p.1).2‖ :=
    ((continuous_snd.comp (hg.comp continuous_snd)).sub
      (continuous_snd.comp (hg.comp continuous_fst))).norm
  have hS : IsOpen (occCylPairs g ρ R) :=
    (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
  have : Function.uncurry (occKernel g ρ R) = (occCylPairs g ρ R).indicator 1 := by
    funext p; rfl
  rw [this]
  exact measurable_one.indicator hS.measurableSet

/-- **Mass of a transported cylinder**: if `f_in ≤ F` and `g` preserves Lebesgue measure, then
`∫ k(z, ·) f_in dz = (f_in dz)(g⁻¹(B_ρ × B_R)) ≤ F |B_1|² ρ³ R³`. -/
theorem integral_occKernel_le {fin : Phase → ℝ} {F : ℝ} (hF0 : 0 ≤ F) (hF : ∀ z, fin z ≤ F)
    {g : Phase → Phase} (hg : MeasurePreserving g volume volume) {ρ R : ℝ} (hρ : 0 ≤ ρ)
    (hR : 0 ≤ R) (z : Phase) :
    ∫ z', occKernel g ρ R z z' ∂(initialMeasure fin) ≤
      F * (volume.real (Metric.ball (0 : Pos) 1)) ^ 2 * ρ ^ 3 * R ^ 3 := by
  set A : Set Phase := Metric.ball (g z).1 ρ ×ˢ Metric.ball (g z).2 R with hAdef
  have hA : MeasurableSet A := (Metric.isOpen_ball.prod Metric.isOpen_ball).measurableSet
  have hmem : ∀ z', (z, z') ∈ occCylPairs g ρ R ↔ z' ∈ g ⁻¹' A := fun z' => by
    simp [occCylPairs, hAdef, Metric.mem_ball, dist_eq_norm]
  have hsec : (fun z' => occKernel g ρ R z z') = (g ⁻¹' A).indicator 1 := by
    funext z'
    unfold occKernel
    by_cases hz : (z, z') ∈ occCylPairs g ρ R
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem ((hmem z').1 hz)]; rfl
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h => hz ((hmem z').2 h))]
  rw [hsec, integral_indicator_one (hg.measurable hA), measureReal_def]
  set V : ℝ := volume.real (Metric.ball (0 : Pos) 1) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hVe : volume (Metric.ball (0 : Pos) 1) = ENNReal.ofReal V := by
    rw [hV, measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  have hball : ∀ (c : Pos) {r : ℝ}, 0 ≤ r →
      volume (Metric.ball c r) = ENNReal.ofReal (r ^ 3) * ENNReal.ofReal V := by
    intro c r hr
    rw [Measure.addHaar_ball volume c hr, finrank_euclideanSpace_fin, hVe]
  calc initialMeasure fin (g ⁻¹' A)
      = ∫⁻ x in g ⁻¹' A, ENNReal.ofReal (fin x) := withDensity_apply _ (hg.measurable hA)
    _ ≤ ∫⁻ _ in g ⁻¹' A, ENNReal.ofReal F :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hF x)
    _ = ENNReal.ofReal F * volume (g ⁻¹' A) := setLIntegral_const _ _
    _ = ENNReal.ofReal F * volume A := by rw [hg.measure_preimage hA.nullMeasurableSet]
    _ = ENNReal.ofReal F * (volume (Metric.ball (g z).1 ρ) * volume (Metric.ball (g z).2 R)) := by
        rw [hAdef]
        exact congrArg _ (Measure.prod_prod (μ := (volume : Measure Pos))
          (ν := (volume : Measure Pos)) _ _)
    _ = ENNReal.ofReal (F * V ^ 2 * ρ ^ 3 * R ^ 3) := by
        rw [hball _ hρ, hball _ hR, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hF0, ENNReal.ofReal_pow hV0]
        ring

/-! ### Bad events and their probability -/

/-- The bad event of the row Bernstein inequality for the cylinder kernel `occKernel g ρ R`
centred at `Z_i`, at level `A log N`. -/
def occBad (μ : Measure Phase) {N : ℕ} (i : Fin N) (g : Phase → Phase) (ρ R A : ℝ) :
    Set (Config N) :=
  {Z | 2 * (((N - 1 : ℕ) : ℝ) * ∫ z', occKernel g ρ R (Z i) z' ∂μ + A * Real.log N * 1) ≤
    ∑ j ∈ Finset.univ.erase i, occKernel g ρ R (Z i) (Z j)}

/-- **Conditional binomial tail** (row Bernstein, A.I6.2): each bad event has probability
`≤ N^{-A}`. -/
theorem occBad_le {fin : Phase → ℝ} [IsProbabilityMeasure (initialMeasure fin)] {N : ℕ}
    (hN : 1 ≤ N) (i : Fin N) {g : Phase → Phase} (hg : Continuous g) (ρ R : ℝ) {A : ℝ}
    (hA : 0 ≤ A) :
    initialLaw fin N (occBad (initialMeasure fin) i g ρ R A) ≤
      ENNReal.ofReal ((N : ℝ) ^ (-A)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hB := bernstein_row_conditional (initialMeasure fin) i (occKernel g ρ R) 1 one_pos
    (measurable_uncurry_occKernel hg ρ R) (fun z z' => occKernel_mem g ρ R z z')
    (A * Real.log N) (by positivity)
  unfold initialLaw occBad
  refine hB.trans (le_of_eq ?_)
  rw [Real.rpow_def_of_pos hN0]
  congr 2
  ring

/-! ### Covering a cylinder by the enlarged cylinder at a mesh time -/

/-- **Doubled cylinder at a mesh time**: if all members of `S` are in `B_a(x) × B_r(v)` at time
`t` (in `[0, T]`, `|E| ≤ C_E`), `j₀ ∈ S`, `t_k ∈ [0, T]`, `|t - t_k| ≤ h`,
`2a + (2r + 2 C_E h) h ≤ ρ` and `2r + 2 C_E h ≤ R`, then
`#S ≤ 1 + ∑_{j ≠ j₀} k_{t_k}(Z_{j₀}, Z_j)` with `k_{t_k} = occKernel φ_{t_k,0} ρ R`. -/
theorem occAux_card_le {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) {T CE : ℝ}
    (hE : ∀ τ ∈ Set.Icc 0 T, ∀ x, ‖selfField ω f τ x‖ ≤ CE) {N : ℕ} (Z₀ : Config N)
    {t tk h a r ρ R : ℝ} (ht : t ∈ Set.Icc 0 T) (htk : tk ∈ Set.Icc 0 T) (hth : |t - tk| ≤ h)
    (hρ : 2 * a + (2 * r + 2 * CE * h) * h ≤ ρ) (hR : 2 * r + 2 * CE * h ≤ R)
    (x v : Pos) (S : Finset (Fin N))
    (hS : ∀ i ∈ S, ‖(φ t 0 (Z₀ i)).1 - x‖ < a ∧ ‖(φ t 0 (Z₀ i)).2 - v‖ < r)
    {j₀ : Fin N} (hj₀ : j₀ ∈ S) :
    (S.card : ℝ) ≤ 1 + ∑ j ∈ Finset.univ.erase j₀, occKernel (φ tk 0) ρ R (Z₀ j₀) (Z₀ j) := by
  classical
  set k : Fin N → ℝ := fun j => occKernel (φ tk 0) ρ R (Z₀ j₀) (Z₀ j) with hk
  set G : Fin N → ℝ := fun i => if i = j₀ then 1 else k i with hG
  have hk0 : ∀ j, 0 ≤ k j := fun j => (occKernel_mem _ _ _ _ _).1
  have hG0 : ∀ i, 0 ≤ G i := fun i => by
    simp only [hG]; split_ifs
    · exact zero_le_one
    · exact hk0 i
  have hGS : ∀ i ∈ S, 1 ≤ G i := by
    intro i hi
    by_cases hij : i = j₀
    · simp [hG, hij]
    · simp only [hG, hij, ite_false, hk]
      obtain ⟨hxi, hvi⟩ := hS i hi
      obtain ⟨hxj, hvj⟩ := hS j₀ hj₀
      have hx2 : ‖(φ t 0 (Z₀ i)).1 - (φ t 0 (Z₀ j₀)).1‖ < 2 * a := by
        calc _ ≤ ‖(φ t 0 (Z₀ i)).1 - x‖ + ‖x - (φ t 0 (Z₀ j₀)).1‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < 2 * a := by rw [norm_sub_rev x]; linarith
      have hv2 : ‖(φ t 0 (Z₀ i)).2 - (φ t 0 (Z₀ j₀)).2‖ < 2 * r := by
        calc _ ≤ ‖(φ t 0 (Z₀ i)).2 - v‖ + ‖v - (φ t 0 (Z₀ j₀)).2‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < 2 * r := by rw [norm_sub_rev v]; linarith
      obtain ⟨hv', hx'⟩ := occAux_rel_move hφ hE htk ht hth (Z₀ j₀) (Z₀ i) hx2 hv2
      rw [occKernel_eq_one (by linarith) (by linarith)]
  have h1 : (S.card : ℝ) = ∑ i ∈ S, (1 : ℝ) := by simp
  calc (S.card : ℝ) = ∑ i ∈ S, (1 : ℝ) := h1
    _ ≤ ∑ i ∈ S, G i := Finset.sum_le_sum hGS
    _ ≤ ∑ i ∈ Finset.univ, G i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hG0 i
    _ = G j₀ + ∑ i ∈ Finset.univ.erase j₀, G i :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
    _ = 1 + ∑ j ∈ Finset.univ.erase j₀, k j := by
        congr 1
        · simp [hG]
        · refine Finset.sum_congr rfl fun i hi => ?_
          simp [hG, Finset.ne_of_mem_erase hi]

/-! ### Scale facts -/

/-- `η = (N ε)^{-1/2} ≥ 1/N` for `N ≥ 1` and `β ≥ 0`. -/
theorem inv_le_etaScale {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ)⁻¹ ≤ etaScale β N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hN0 _
  have hε1 : cutoffScale β N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  unfold etaScale
  calc (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    _ ≤ ((N : ℝ) * cutoffScale β N) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)

/-- `L^{-5} = N^{-5/42} ≥ 1/N` for `N ≥ 1`. -/
theorem inv_le_lScale_rpow {N : ℕ} (hN : 1 ≤ N) : (N : ℝ)⁻¹ ≤ lScale N ^ (-5 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold lScale
  rw [← Real.rpow_mul (by positivity)]
  calc (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

/-! ### Mesh and radii grid -/

/-- Time mesh: for `t ∈ [0, T]`, `h > 0` and `T ≤ M h`, `k = ⌊t/h⌋ ≤ M` has `k h ∈ [0, T]` and
`|t - k h| ≤ h`. -/
theorem occAux_mesh {T h t : ℝ} {M : ℕ} (hh : 0 < h) (hMh : T ≤ M * h) (ht : t ∈ Set.Icc 0 T) :
    ∃ k ∈ Finset.range (M + 1), (k : ℝ) * h ∈ Set.Icc 0 T ∧ |t - k * h| ≤ h := by
  have htn : 0 ≤ t / h := div_nonneg ht.1 hh.le
  have hk1 : ((⌊t / h⌋₊ : ℕ) : ℝ) ≤ t / h := Nat.floor_le htn
  have hk2 : t / h < ⌊t / h⌋₊ + 1 := Nat.lt_floor_add_one _
  have hkh1 : ((⌊t / h⌋₊ : ℕ) : ℝ) * h ≤ t := by rwa [le_div_iff₀ hh] at hk1
  have hkh2 : t < (⌊t / h⌋₊ + 1) * h := by rwa [div_lt_iff₀ hh] at hk2
  refine ⟨⌊t / h⌋₊, ?_, ⟨by positivity, hkh1.trans ht.2⟩, ?_⟩
  · rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_of_le
    rw [div_le_iff₀ hh]
    exact ht.2.trans hMh
  · rw [abs_of_nonneg (by linarith)]
    linarith

/-- Radii grid: for `1/N ≤ r ≤ 2` there is `m ≤ 2N` with `r ≤ m/N ≤ 2r`. -/
theorem occAux_radius {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr1 : (N : ℝ)⁻¹ ≤ r) (hr2 : r ≤ 2) :
    ∃ m ∈ Finset.range (2 * N + 1), r ≤ (m : ℝ) / N ∧ (m : ℝ) / N ≤ 2 * r := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr1
  have hm1 : r * N ≤ (⌈r * N⌉₊ : ℕ) := Nat.le_ceil _
  have hm2 : ((⌈r * N⌉₊ : ℕ) : ℝ) < r * N + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨⌈r * N⌉₊, ?_, ?_, ?_⟩
  · rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.ceil_le.2
    push_cast
    have : r * N ≤ 2 * N := mul_le_mul_of_nonneg_right hr2 hN0.le
    linarith
  · rw [le_div_iff₀ hN0]; exact hm1
  · have h1 : ((⌈r * N⌉₊ : ℕ) : ℝ) / N < r + (N : ℝ)⁻¹ := by
      rw [div_lt_iff₀ hN0, add_mul, inv_mul_cancel₀ hN0.ne']; exact hm2
    linarith

/-! ### The count on a good configuration -/

/-- **Count of a cylinder on a good configuration**: under the hypotheses of `occAux_card_le`, if
moreover `Z₀` is outside the bad event `occBad` of the centre `j₀` at the mesh time `t_k` and
`φ_{t_k,0}` preserves Lebesgue measure, then
`#S ≤ 1 + 2 (N F |B_1|² ρ³ R³ + A log N)`. -/
theorem occAux_card_bound {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) {T CE : ℝ}
    (hE : ∀ τ ∈ Set.Icc 0 T, ∀ x, ‖selfField ω f τ x‖ ≤ CE)
    {fin : Phase → ℝ} {F : ℝ} (hF0 : 0 ≤ F) (hF : ∀ z, fin z ≤ F)
    {N : ℕ} (Z₀ : Config N) {t tk h a r ρ R A : ℝ} (ht : t ∈ Set.Icc 0 T)
    (htk : tk ∈ Set.Icc 0 T) (hth : |t - tk| ≤ h)
    (hmp : MeasurePreserving (φ tk 0) volume volume) (hρ0 : 0 ≤ ρ) (hR0 : 0 ≤ R)
    (hρ : 2 * a + (2 * r + 2 * CE * h) * h ≤ ρ) (hR : 2 * r + 2 * CE * h ≤ R)
    (x v : Pos) (S : Finset (Fin N))
    (hS : ∀ i ∈ S, ‖(φ t 0 (Z₀ i)).1 - x‖ < a ∧ ‖(φ t 0 (Z₀ i)).2 - v‖ < r)
    {j₀ : Fin N} (hj₀ : j₀ ∈ S)
    (hgood : Z₀ ∉ occBad (initialMeasure fin) j₀ (φ tk 0) ρ R A) :
    (S.card : ℝ) ≤ 1 + 2 * ((N : ℝ) * (F * (volume.real (Metric.ball (0 : Pos) 1)) ^ 2 *
      ρ ^ 3 * R ^ 3) + A * Real.log N) := by
  have hcard := occAux_card_le hφ hE Z₀ ht htk hth hρ hR x v S hS hj₀
  have hnb : ∑ j ∈ Finset.univ.erase j₀, occKernel (φ tk 0) ρ R (Z₀ j₀) (Z₀ j) <
      2 * (((N - 1 : ℕ) : ℝ) * ∫ z', occKernel (φ tk 0) ρ R (Z₀ j₀) z' ∂(initialMeasure fin) +
        A * Real.log N * 1) := by
    simpa [occBad] using hgood
  have hI := integral_occKernel_le hF0 hF hmp hρ0 hR0 (Z₀ j₀)
  have hI0 : 0 ≤ ∫ z', occKernel (φ tk 0) ρ R (Z₀ j₀) z' ∂(initialMeasure fin) :=
    integral_nonneg fun z' => (occKernel_mem _ _ _ _ _).1
  have hN1c : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  have hNI := mul_le_mul hN1c hI hI0 (Nat.cast_nonneg N)
  linarith

/-- **`eq:occ` on a good configuration**: if `Z₀` avoids all bad events at the mesh times
`k h`, `k ≤ M` (`T ≤ M h`, `C_E h ≤ 1/N`, `8 h ≤ 2 C₁/N`) and radii `4 m/N`, `m ≤ 2N`, then
`eq:occ` holds at every `t ∈ [0, T]` with `C₂ = 1/log 2 + 2A + 2 · 64 · 512 F |B_1|² C₁³`. -/
theorem occAux_occ_of_good {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) {T CE : ℝ}
    (hE : ∀ τ ∈ Set.Icc 0 T, ∀ x, ‖selfField ω f τ x‖ ≤ CE)
    {β C₁ : ℝ} (hβ : 0 ≤ β) (hC₁ : 0 < C₁) {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (hh0 : 0 < h) {M : ℕ}
    (hMh : T ≤ M * h) (hCEh : CE * h ≤ (N : ℝ)⁻¹) (h8h : 8 * h ≤ 2 * C₁ * (N : ℝ)⁻¹)
    {fin : Phase → ℝ} {F : ℝ} (hF0 : 0 ≤ F) (hF : ∀ z, fin z ≤ F)
    (hmp : ∀ s ∈ Set.Icc 0 T, MeasurePreserving (φ s 0) volume volume)
    {A : ℝ} (hA : 0 ≤ A) (Z₀ : Config N)
    (hgood : ∀ i : Fin N, ∀ k ∈ Finset.range (M + 1), ∀ m ∈ Finset.range (2 * N + 1),
      Z₀ ∉ occBad (initialMeasure fin) i (φ (k * h) 0) (4 * C₁ * etaScale β N)
        (4 * ((m : ℝ) / N)) A)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    OccupationCondition β C₁ (1 / Real.log 2 + 2 * A +
      2 * (F * (volume.real (Metric.ball (0 : Pos) 1)) ^ 2 * 64 * C₁ ^ 3 * 512))
      (fun i => φ t 0 (Z₀ i)) := by
  intro x v r hr1 hr2
  have hN1' : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hηN : (N : ℝ)⁻¹ ≤ etaScale β N := inv_le_etaScale hβ hN1'
  have hη0 : 0 < etaScale β N := lt_of_lt_of_le (by positivity) hηN
  have hrN : (N : ℝ)⁻¹ ≤ r := (inv_le_lScale_rpow hN1').trans hr1
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hrN
  have hV0 : 0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlog0 : 0 ≤ Real.log N := by linarith
  suffices key : ∀ S : Finset (Fin N), (∀ i ∈ S, ‖(φ t 0 (Z₀ i)).1 - x‖ < C₁ * etaScale β N ∧
      ‖(φ t 0 (Z₀ i)).2 - v‖ < r) →
      (S.card : ℝ) ≤ (1 / Real.log 2 + 2 * A +
        2 * (F * (volume.real (Metric.ball (0 : Pos) 1)) ^ 2 * 64 * C₁ ^ 3 * 512)) *
        (Real.log N + N * etaScale β N ^ 3 * r ^ 3) from
    key _ fun i hi => (Finset.mem_filter.1 hi).2
  intro S hS
  generalize hηdef : etaScale β N = η at hη0 hηN hgood hS ⊢
  generalize hVdef : volume.real (Metric.ball (0 : Pos) 1) = V at hV0 ⊢
  have hX0 : 0 ≤ (N : ℝ) * η ^ 3 * r ^ 3 := by positivity
  have hP0 : 0 ≤ F * V ^ 2 * 64 * C₁ ^ 3 * 512 := by positivity
  rcases S.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨k, hk, htk, hth⟩ := occAux_mesh hh0 hMh ht
  obtain ⟨m, hm, hR1, hR2⟩ := occAux_radius hN1' hrN hr2
  have hCEhr : CE * h ≤ r := hCEh.trans hrN
  have hρ : 2 * (C₁ * η) + (2 * r + 2 * CE * h) * h ≤ 4 * C₁ * η := by
    have h1 : (2 * r + 2 * CE * h) * h ≤ 4 * r * h :=
      mul_le_mul_of_nonneg_right (by linarith) hh0.le
    have h2 : 4 * r * h ≤ 8 * h := mul_le_mul_of_nonneg_right (by linarith) hh0.le
    have h3 : 2 * C₁ * (N : ℝ)⁻¹ ≤ 2 * C₁ * η := mul_le_mul_of_nonneg_left hηN (by linarith)
    linarith
  have hR : 2 * r + 2 * CE * h ≤ 4 * ((m : ℝ) / N) := by linarith
  have hb := occAux_card_bound hφ hE hF0 hF Z₀ ht htk hth (hmp _ htk) (by positivity)
    (by positivity) hρ hR x v S hS hj₀ (hgood j₀ k hk m hm)
  rw [hVdef] at hb
  set R := (m : ℝ) / N with hRdef
  have hR0 : 0 ≤ R := by positivity
  have h4R : (4 * R) ^ 3 ≤ 512 * r ^ 3 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 * R) (by linarith : 4 * R ≤ 8 * r) 3
    have e : (8 * r) ^ 3 = 512 * r ^ 3 := by ring
    linarith
  have hmass : (N : ℝ) * (F * V ^ 2 * (4 * C₁ * η) ^ 3 * (4 * R) ^ 3) ≤
      (F * V ^ 2 * 64 * C₁ ^ 3 * 512) * ((N : ℝ) * η ^ 3 * r ^ 3) := by
    have e : (N : ℝ) * (F * V ^ 2 * (4 * C₁ * η) ^ 3 * (4 * R) ^ 3) =
        ((N : ℝ) * F * V ^ 2 * 64 * C₁ ^ 3 * η ^ 3) * (4 * R) ^ 3 := by ring
    have e2 : (F * V ^ 2 * 64 * C₁ ^ 3 * 512) * ((N : ℝ) * η ^ 3 * r ^ 3) =
        ((N : ℝ) * F * V ^ 2 * 64 * C₁ ^ 3 * η ^ 3) * (512 * r ^ 3) := by ring
    rw [e, e2]
    exact mul_le_mul_of_nonneg_left h4R (by positivity)
  have h1log : 1 ≤ 1 / Real.log 2 * Real.log N := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hl2]; linarith
  have hextra : 0 ≤ (1 / Real.log 2 + 2 * A) * ((N : ℝ) * η ^ 3 * r ^ 3) +
      2 * (F * V ^ 2 * 64 * C₁ ^ 3 * 512) * Real.log N := by positivity
  have e3 : (1 / Real.log 2 + 2 * A + 2 * (F * V ^ 2 * 64 * C₁ ^ 3 * 512)) *
      (Real.log N + N * η ^ 3 * r ^ 3) =
      1 / Real.log 2 * Real.log N + 2 * A * Real.log N +
        2 * (F * V ^ 2 * 64 * C₁ ^ 3 * 512) * ((N : ℝ) * η ^ 3 * r ^ 3) +
      ((1 / Real.log 2 + 2 * A) * ((N : ℝ) * η ^ 3 * r ^ 3) +
        2 * (F * V ^ 2 * 64 * C₁ ^ 3 * 512) * Real.log N) := by ring
  rw [e3]
  linarith

/-! ### The union bound -/

/-- The polynomial count of bad events: `N (QN+1)(2N+1) N^{-(D+3)} ≤ 3(Q+1) N^{-D}`. -/
theorem occAux_count_le {N Q : ℕ} (hN : 1 ≤ N) (D : ℝ) :
    (N : ℝ) * (((Q * N + 1 : ℕ) : ℝ) * (((2 * N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (-(D + 3)))) ≤
      3 * ((Q : ℝ) + 1) * (N : ℝ) ^ (-D) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hpow : (N : ℝ) ^ (-(D + 3)) = (N : ℝ) ^ (-D) * ((N : ℝ) ^ 3)⁻¹ := by
    rw [show -(D + 3) = -D + -(3 : ℝ) by ring, Real.rpow_add hN0,
      Real.rpow_neg hN0.le (3 : ℝ), Real.rpow_ofNat]
  rw [hpow]
  have hy : 0 < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hN0 _
  have hpoly : (N : ℝ) * (((Q * N + 1 : ℕ) : ℝ) * ((2 * N + 1 : ℕ) : ℝ)) ≤
      3 * ((Q : ℝ) + 1) * (N : ℝ) ^ 3 := by
    push_cast
    have h1 : (Q : ℝ) * N + 1 ≤ ((Q : ℝ) + 1) * N := by
      have : (Q : ℝ) * N + 1 ≤ (Q : ℝ) * N + N := by linarith
      linarith
    have h2 : 2 * (N : ℝ) + 1 ≤ 3 * N := by linarith
    calc (N : ℝ) * (((Q : ℝ) * N + 1) * (2 * N + 1))
        ≤ N * ((((Q : ℝ) + 1) * N) * (3 * N)) := by gcongr
      _ = 3 * ((Q : ℝ) + 1) * (N : ℝ) ^ 3 := by ring
  have hN3 : 0 < (N : ℝ) ^ 3 := by positivity
  calc (N : ℝ) * (((Q * N + 1 : ℕ) : ℝ) * (((2 * N + 1 : ℕ) : ℝ) *
        ((N : ℝ) ^ (-D) * ((N : ℝ) ^ 3)⁻¹)))
      = (N : ℝ) * (((Q * N + 1 : ℕ) : ℝ) * ((2 * N + 1 : ℕ) : ℝ)) * ((N : ℝ) ^ 3)⁻¹ *
          (N : ℝ) ^ (-D) := by ring
    _ ≤ 3 * ((Q : ℝ) + 1) * (N : ℝ) ^ 3 * ((N : ℝ) ^ 3)⁻¹ * (N : ℝ) ^ (-D) := by gcongr
    _ = 3 * ((Q : ℝ) + 1) * (N : ℝ) ^ (-D) := by field_simp

/-- **`eq:occ` for the independent characteristics, from explicit bounds** (rev3 L656-663,
R3.2.6; B.2.11): if `f_in dz` is a probability measure with `f_in ≤ F`, `|E_τ| ≤ C_E` and `E_τ`
is `K`-Lipschitz on `[0, T]`, then for every `C₁, D > 0` there are `C₂, C_D` (depending on
`T, F, C_E, C₁, D` only) with `P(∃ t ∈ [0, T], ¬ eq:occ at t) ≤ C_D N^{-D}` for `N ≥ 2`.

Proof: with `h = T/(QN)` (`Q ≥ T C_E + 4T/C₁`), mesh times `t_k = k h`, `k ≤ QN`, radii
`R_m = m/N`, `m ≤ 2N`, and `A = D + 3`, the event is covered by the bad events of the row
Bernstein inequality for the kernels `occKernel φ_{t_k,0} (4C₁η) (4R_m)` centred at `Z_i`
(`occAux_occ_of_good`); each has probability `≤ N^{-A}` (`occBad_le`) and there are
`≤ 3(Q+1)N³` of them (`occAux_count_le`). -/
theorem occupation_prob_le_of_bounds {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ} (hT : 0 < T)
    {β : ℝ} (hβ : 0 ≤ β) {fin : Phase → ℝ} [IsProbabilityMeasure (initialMeasure fin)]
    {F CE : ℝ} (hF0 : 0 ≤ F) (hF : ∀ z, fin z ≤ F) (hCE : 0 ≤ CE) {C₁ D : ℝ} (hC₁ : 0 < C₁)
    (hD : 0 < D) :
    ∃ C₂ CD : ℝ, ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f →
      (∀ τ ∈ Set.Icc 0 T, ∀ x, ‖selfField ω f τ x‖ ≤ CE) →
      ∀ K : NNReal, (∀ τ ∈ Set.Icc 0 T, LipschitzWith K (selfField ω f τ)) →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ → ∀ N : ℕ, 2 ≤ N →
        initialLaw fin N {Z₀ | ∃ t ∈ Set.Icc (0 : ℝ) T,
            ¬ OccupationCondition β C₁ C₂ (fun i => φ t 0 (Z₀ i))} ≤
          ENNReal.ofReal (CD * (N : ℝ) ^ (-D)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, T * CE + 4 * T / C₁ ≤ Q := exists_nat_ge _
  refine ⟨1 / Real.log 2 + 2 * (D + 3) +
      2 * (F * (volume.real (Metric.ball (0 : Pos) 1)) ^ 2 * 64 * C₁ ^ 3 * 512),
    3 * (((Q + 1 : ℕ) : ℝ) + 1), fun f hf hE K hLip φ hφ N hN => ?_⟩
  have hN1' : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1'
  have hTC : 0 ≤ 4 * T / C₁ := by positivity
  have hTCE : 0 ≤ T * CE := by positivity
  set Q' : ℕ := Q + 1 with hQ'
  have hQ'1 : (1 : ℝ) ≤ Q' := by simp [hQ']
  have hQ'ge : T * CE + 4 * T / C₁ ≤ Q' := by simp only [hQ', Nat.cast_add, Nat.cast_one]; linarith
  have hQN : (0 : ℝ) < (Q' : ℝ) * N := by positivity
  have hh0 : 0 < T / ((Q' : ℝ) * N) := by positivity
  have hMh : T ≤ ((Q' * N : ℕ) : ℝ) * (T / ((Q' : ℝ) * N)) := by
    push_cast; rw [mul_div_cancel₀ _ hQN.ne']
  have hCEh : CE * (T / ((Q' : ℝ) * N)) ≤ (N : ℝ)⁻¹ := by
    have e : CE * (T / ((Q' : ℝ) * N)) = (T * CE) / Q' * (N : ℝ)⁻¹ := by field_simp
    rw [e]
    have : T * CE / Q' ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc T * CE / Q' * (N : ℝ)⁻¹ ≤ 1 * (N : ℝ)⁻¹ := by gcongr
      _ = _ := one_mul _
  have h8h : 8 * (T / ((Q' : ℝ) * N)) ≤ 2 * C₁ * (N : ℝ)⁻¹ := by
    have e : 8 * (T / ((Q' : ℝ) * N)) = 2 * C₁ * ((4 * T / C₁) / Q' * (N : ℝ)⁻¹) := by
      field_simp; ring
    rw [e]
    have : 4 * T / C₁ / Q' ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h3 : 4 * T / C₁ / Q' * (N : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ := by
      calc 4 * T / C₁ / Q' * (N : ℝ)⁻¹ ≤ 1 * (N : ℝ)⁻¹ := by gcongr
        _ = _ := one_mul _
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have hcont : Continuous fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2 :=
    IsVlasovCharacteristic.continuous hω hf hφ
  have hgc : ∀ s : ℝ, Continuous (φ s 0) := fun s =>
    hcont.comp (by fun_prop : Continuous fun z : Phase => (s, (0 : ℝ), z))
  have hmp : ∀ s ∈ Set.Icc 0 T, MeasurePreserving (φ s 0) volume volume := fun s hs =>
    measurePreserving_characteristic_of_lipschitzOn hω hf hLip hφ hs ⟨le_rfl, hT.le⟩
  set h := T / ((Q' : ℝ) * N) with hh
  set Bad : Fin N → ℕ → ℕ → Set (Config N) := fun i k m =>
    occBad (initialMeasure fin) i (φ (k * h) 0) (4 * C₁ * etaScale β N) (4 * ((m : ℝ) / N))
      (D + 3) with hBad
  have hsub : {Z₀ : Config N | ∃ t ∈ Set.Icc (0 : ℝ) T,
      ¬ OccupationCondition β C₁ (1 / Real.log 2 + 2 * (D + 3) +
        2 * (F * (volume.real (Metric.ball (0 : Pos) 1)) ^ 2 * 64 * C₁ ^ 3 * 512))
        (fun i => φ t 0 (Z₀ i))} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin N)), ⋃ k ∈ Finset.range (Q' * N + 1),
        ⋃ m ∈ Finset.range (2 * N + 1), Bad i k m := by
    rintro Z₀ ⟨t, ht, hocc⟩
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    exact hocc (occAux_occ_of_good hφ hE hβ hC₁ hN hh0 hMh hCEh h8h hF0 hF hmp
      (by linarith) Z₀ (fun i k hk m hm => hnot i (Finset.mem_univ _) k hk m hm) ht)
  calc _ ≤ initialLaw fin N (⋃ i ∈ (Finset.univ : Finset (Fin N)),
          ⋃ k ∈ Finset.range (Q' * N + 1), ⋃ m ∈ Finset.range (2 * N + 1), Bad i k m) :=
        measure_mono hsub
    _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)), ∑ k ∈ Finset.range (Q' * N + 1),
          ∑ m ∈ Finset.range (2 * N + 1), ENNReal.ofReal ((N : ℝ) ^ (-(D + 3))) := by
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        exact occBad_le hN1' i (hgc _) _ _ (by linarith)
    _ = ENNReal.ofReal ((N : ℝ) * (((Q' * N + 1 : ℕ) : ℝ) * (((2 * N + 1 : ℕ) : ℝ) *
          (N : ℝ) ^ (-(D + 3))))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
          nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (3 * ((Q' : ℝ) + 1) * (N : ℝ) ^ (-D)) :=
        ENNReal.ofReal_le_ofReal (occAux_count_le hN1' D)

end CoulombCutoff
