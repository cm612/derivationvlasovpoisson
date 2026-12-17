module

public import CoulombCutoff.Long.S4Pair.AssemblyAuxFlow
public import CoulombCutoff.Long.S2Law.PropLog
public import CoulombCutoff.Long.S2Law.ReferenceDensity
public import CoulombCutoff.Long.S2Law.Bounds
public import CoulombCutoff.Short.S4Average.Pairs
public import CoulombCutoff.Short.S4Average.AssemblyBadAux
public import CoulombCutoff.Long.S4Pair.FixedCore
public import CoulombCutoff.Long.S4Pair.ADiff
public import CoulombCutoff.Long.S4Pair.MeasAuxAe

/-!
# Proposition 5 of rev3: the fixed-time clause and measurability (node B.2.1)

Auxiliary results for the assembly `log_correction_of_pieces` (Proposition 5, `prop:log`,
`eq:fixed`, rev3 L668-681, L1073-1517; node B.2.1) in `Long/S4Pair/Assembly.lean`.

Proved here:
* `isClosed_occupationCondition`: `eq:occ` is a closed condition (the counts of points in open
  boxes are lower semicontinuous);
* `measurable_longRcal_clamp`: `𝓡` is jointly measurable in `(t, Z)` for `t ∈ [0, T]` (the score of
  a jointly continuous positive density is a measurable gradient with parameter);
* `measurableSet_logCorrectionBad_graph`: the graph `{(t, Z) | t ∈ [0, T], Z ∈ LogCorrectionBad(t)}`
  is measurable; it is the set `G` of the fixed-time clause;
* `longRcal_poly_bound`: `|𝓡| ≤ C N⁴` (`|ψ_t| ≤ C_σ N^σ` of `eq:score`, B.2.8, with `σ = 1`;
  `|K_ε| ≤ max(C₀, 1) ε⁻²`; `|E_t| ≤ C`, B.2.9).

Stated here, with an informal proof, and left to their own nodes (risk H):
* `logR_measurable` (`LogRMeasurableStatement`): `R` is jointly measurable;
* `extraDiff_ae_along_flow` (`ExtraDiffAeStatement`): where the cutoff of `eq:inverse` is one near
  `t`, the objects of the fixed-time identity are differentiable at `(t, tl(t, Φ_t Z₀))` for a.e.
  `Z₀` and a.e. `t`;
* `fixed_time_core` (`FixedTimeCoreStatement`): the bound `e^{-Ap}` on the `μ_t^{⊗N}`-measure of
  the exceptional set `LogCorrectionBad` of `eq:fixed` for `P = Pfull`, `Q = flowDerivCap`,
  `R = logR` (the averaging over colourings of §4.6, transferred through B.3.10).

Differs from the paper: none in substance; the three H statements make explicit the claims of
rev3 L1509-1517 ("all derivatives above can be taken almost everywhere", measurability) and of
L1440-1446 ("averaging proves `eq:fixed`") for the explicit `Q`, `R` of `AssemblyAux`.

Main declarations: `isClosed_occupationCondition`, `measurable_longRcal_clamp`,
`measurableSet_logCorrectionBad_graph`, `longRcal_poly_bound`, `logR_measurable`,
`extraDiff_ae_along_flow`, `fixed_time_core`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-! ### Measurability of the exceptional set -/

/-- `eq:occ` (`OccupationCondition`) is a closed condition on `Config N`: for each centre and
radius the number of points in an open box is lower semicontinuous. -/
theorem isClosed_occupationCondition (β C₁ C₂ : ℝ) (N : ℕ) :
    IsClosed {Z : Config N | OccupationCondition β C₁ C₂ Z} := by
  have e : {Z : Config N | OccupationCondition β C₁ C₂ Z} =
      ⋂ x : Pos, ⋂ v : Pos, ⋂ r : ℝ, ⋂ (_ : lScale N ^ (-5 : ℝ) ≤ r), ⋂ (_ : r ≤ 2),
        {Z : Config N | (((Finset.univ : Finset (Fin N)).filter
          (fun i => ‖(Z i).1 - x‖ < C₁ * etaScale β N ∧ ‖(Z i).2 - v‖ < r)).card : ℝ) ≤
            C₂ * (Real.log N + N * etaScale β N ^ 3 * r ^ 3)} := by
    ext Z
    simp only [OccupationCondition, mem_ofPred_eq, mem_iInter]
  rw [e]
  refine isClosed_iInter fun x => isClosed_iInter fun v => isClosed_iInter fun r =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  set b := C₂ * (Real.log N + N * etaScale β N ^ 3 * r ^ 3)
  set a := C₁ * etaScale β N
  rw [← isOpen_compl_iff]
  have e2 : {Z : Config N | (((Finset.univ : Finset (Fin N)).filter
      (fun i => ‖(Z i).1 - x‖ < a ∧ ‖(Z i).2 - v‖ < r)).card : ℝ) ≤ b}ᶜ =
      ⋃ s : Finset (Fin N), ⋃ (_ : b < (s.card : ℝ)),
        ⋂ i ∈ s, {Z : Config N | ‖(Z i).1 - x‖ < a ∧ ‖(Z i).2 - v‖ < r} := by
    ext Z
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, mem_iUnion, mem_iInter]
    constructor
    · intro h
      refine ⟨_, h, fun i hi => ?_⟩
      exact (Finset.mem_filter.1 hi).2
    · rintro ⟨s, hs, hsi⟩
      refine lt_of_lt_of_le hs ?_
      exact_mod_cast Finset.card_le_card fun i hi =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hsi i hi⟩
  rw [e2]
  refine isOpen_iUnion fun s => isOpen_iUnion fun _ => ?_
  refine isOpen_biInter_finset fun i _ => ?_
  have h1 : Continuous fun Z : Config N => ‖(Z i).1 - x‖ :=
    ((continuous_fst.comp (continuous_apply i)).sub continuous_const).norm
  have h2 : Continuous fun Z : Config N => ‖(Z i).2 - v‖ :=
    ((continuous_snd.comp (continuous_apply i)).sub continuous_const).norm
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

/-- `𝓡` is jointly measurable in `(t, Z)` for clamped `t ∈ [0, T]`, for a classical solution `f`
and a jointly continuous density `g` positive on `[0, T]`. -/
theorem measurable_longRcal_clamp {ω : ℝ} {f g : ℝ → Phase → ℝ} {N : ℕ} {Kε : Pos → Pos}
    {T : ℝ} (hT : 0 ≤ T) (hf : IsClassicalVPSolution ω f)
    (hg : Continuous (fun p : ℝ × Phase => g p.1 p.2)) (hpos : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, 0 < g t z)
    (hK : Continuous Kε) :
    Measurable (fun q : ℝ × Config N => longRcal ω f g Kε (clampT T q.1) q.2) := by
  let F : ℝ × Pos → Pos → ℝ := fun p v => Real.log (g (clampT T p.1) (p.2, v))
  have hF : Continuous F.uncurry := by
    have hc : Continuous fun q : (ℝ × Pos) × Pos => g (clampT T q.1.1) (q.1.2, q.2) :=
      hg.comp (((continuous_clampT T).comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    exact hc.log fun q => (hpos _ (clampT_mem hT _) _).ne'
  have h1 := measurable_fderiv_with_param ℝ hF
  have h2 : Measurable fun p : (ℝ × Pos) × Pos => gradient (F p.1) p.2 := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp h1
  have hs : Measurable fun p : ℝ × Phase => score g (clampT T p.1) p.2 := by
    have h3 : Measurable fun p : ℝ × Phase => ((p.1, p.2.1), p.2.2) :=
      (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
    exact h2.comp h3
  have hE : Continuous fun p : ℝ × Pos => selfField ω f p.1 p.2 := hf.field_continuous
  unfold longRcal
  refine (Finset.measurable_sum _ fun i _ => ?_).neg
  have hsi : Measurable fun q : ℝ × Config N => score g (clampT T q.1) (q.2 i) :=
    hs.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hFi : Measurable fun q : ℝ × Config N => particleForce Kε q.2 i :=
    (continuous_particleForce_apply hK i).measurable.comp measurable_snd
  have hEi : Measurable fun q : ℝ × Config N => selfField ω f (clampT T q.1) (q.2 i).1 :=
    hE.measurable.comp (((continuous_clampT T).measurable.comp measurable_fst).prodMk
      (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))
  exact hsi.inner (hFi.sub hEi)

/-- **The set `G` of the fixed-time clause is measurable** (B.2.1): for `P` continuous on
`[0, T] × Config N`, `Q, R` and (clamped) `𝓡` measurable, the graph of `t ↦ LogCorrectionBad(t)`
over `[0, T]` is a measurable subset of `ℝ × Config N`. -/
theorem measurableSet_logCorrectionBad_graph {ω : ℝ} {f g : ℝ → Phase → ℝ} {N : ℕ}
    {Kε : Pos → Pos} {P Q R : ℝ → Config N → ℝ} {β κ C c₁ A C₁ C₂ T : ℝ}
    (hP : ContinuousOn (fun q : ℝ × Config N => P q.1 q.2)
      (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N))))
    (hQ : Measurable (Function.uncurry Q)) (hR : Measurable (Function.uncurry R))
    (hRc : Measurable (fun q : ℝ × Config N => longRcal ω f g Kε (clampT T q.1) q.2)) :
    MeasurableSet {q : ℝ × Config N | q.1 ∈ Icc (0 : ℝ) T ∧
      q.2 ∈ LogCorrectionBad ω f g Kε P Q R β κ C c₁ A C₁ C₂ q.1} := by
  set S := Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)) with hS_def
  have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hO : MeasurableSet {q : ℝ × Config N | OccupationCondition β C₁ C₂ q.2} :=
    (isClosed_occupationCondition β C₁ C₂ N).measurableSet.preimage measurable_snd
  obtain ⟨u, hu, hPu⟩ := (continuousOn_iff'.1 hP)
    {x : ℝ | lScale N ^ (-c₁) * pLong β κ N < |x|} (isOpen_lt continuous_const continuous_abs)
  have h2 : MeasurableSet {q : ℝ × Config N | C * A * pLong β κ N + R q.1 q.2 <
      |longRcal ω f g Kε (clampT T q.1) q.2 - Q q.1 q.2|} :=
    measurableSet_lt (measurable_const.add hR) (hRc.sub hQ).abs
  have e : {q : ℝ × Config N | q.1 ∈ Icc (0 : ℝ) T ∧
      q.2 ∈ LogCorrectionBad ω f g Kε P Q R β κ C c₁ A C₁ C₂ q.1} =
      S ∩ {q : ℝ × Config N | OccupationCondition β C₁ C₂ q.2} ∩
        ((u ∩ S) ∪ {q : ℝ × Config N | C * A * pLong β κ N + R q.1 q.2 <
          |longRcal ω f g Kε (clampT T q.1) q.2 - Q q.1 q.2|}) := by
    ext q
    have hPu' : q ∈ u ∩ S ↔ q ∈ S ∧ lScale N ^ (-c₁) * pLong β κ N < |P q.1 q.2| := by
      rw [← hPu]
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
      tauto
    simp only [LogCorrectionBad, mem_ofPred_eq, mem_inter_iff, mem_union, hS_def, mem_prod,
      mem_univ, and_true] at hPu' ⊢
    constructor
    · rintro ⟨hq, hocc, hbad⟩
      refine ⟨⟨hq, hocc⟩, ?_⟩
      rcases hbad with h | h
      · exact Or.inl (hPu'.2 ⟨hq, h⟩)
      · right
        rwa [clampT_of_mem hq]
    · rintro ⟨⟨hq, hocc⟩, h⟩
      refine ⟨hq, hocc, ?_⟩
      rcases h with h | h
      · exact Or.inl (hPu'.1 h).2
      · right
        rwa [clampT_of_mem hq] at h
  rw [e]
  exact (hS.inter hO).inter ((hu.measurableSet.inter hS).union h2)

/-! ### A polynomial bound on `𝓡` -/

/-- `|K_ε(x)| ≤ max(C₀, 1) ε⁻²` for a cutoff kernel (`K_ε = K` off `B_ε`, `K_ε(0) = 0` and the
Lipschitz bound `C₀ ε⁻³` on `B_ε`). -/
theorem IsCutoffKernel.norm_le_of_long {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hε : 0 < ε) (hK : IsCutoffKernel ω ε C₀ Kε) (x : Pos) :
    ‖Kε x‖ ≤ max C₀ 1 * (ε ^ 2)⁻¹ := by
  have hω1 : |ω| = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with rfl | rfl <;> simp
  have hC₀ := hK.nonneg_C₀ hε
  rcases le_or_gt ε ‖x‖ with hx | hx
  · rw [hK.eq_outside x hx, coulombKernel, norm_smul, Real.norm_eq_abs, abs_mul, hω1, one_mul]
    have hx0 : 0 < ‖x‖ := hε.trans_le hx
    rw [abs_of_pos (by positivity : 0 < (‖x‖ ^ 3)⁻¹)]
    have e : (‖x‖ ^ 3)⁻¹ * ‖x‖ = (‖x‖ ^ 2)⁻¹ := by field_simp
    rw [e]
    calc (‖x‖ ^ 2)⁻¹ ≤ (ε ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le hx 2)
      _ = 1 * (ε ^ 2)⁻¹ := (one_mul _).symm
      _ ≤ max C₀ 1 * (ε ^ 2)⁻¹ := by gcongr; exact le_max_right _ _
  · have h0 : Kε 0 = 0 := by
      have := hK.odd 0
      rw [neg_zero] at this
      have h2 : (2 : ℝ) • Kε 0 = 0 := by rw [two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel _
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have h1 := hK.lipschitz x 0
    rw [h0, sub_zero, sub_zero] at h1
    calc ‖Kε x‖ ≤ C₀ * (ε ^ 3)⁻¹ * ‖x‖ := h1
      _ ≤ C₀ * (ε ^ 3)⁻¹ * ε := by gcongr
      _ = C₀ * (ε ^ 2)⁻¹ := by field_simp
      _ ≤ max C₀ 1 * (ε ^ 2)⁻¹ := by gcongr; exact le_max_left _ _

/-- **`|𝓡| ≤ C N⁴`** (B.2.1; rev3 L1509-1517 "polynomial bounds"): from `|ψ_t| ≤ C_σ N^σ`
(`eq:score`, B.2.8, `σ = 1`), `|E_t| ≤ C` (B.2.9) and `|F_i| ≤ max(C₀, 1) ε⁻² ≤ max(C₀, 1) N²`. -/
theorem longRcal_poly_bound {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {β : ℝ}
    (hβ : β ∈ Icc (1 / 2 : ℝ) (14 / 25)) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (hfin : IsLongDatum W n fin) {ϕ : Phase → ℝ} (hϕ : IsMollifier ϕ) {Cg : ℝ}
    (hCg : MollifierConstant ϕ Cg W fin) (C₀ : ℝ) :
    ∃ Cp : ℝ, ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ Z : Config N,
        |longRcal ω f (referenceDensity ϕ Cg W fin φ N) Kε t Z| ≤ Cp * (N : ℝ) ^ (4 : ℕ) := by
  obtain ⟨Cr, Cσ, Csα, hR⟩ := referenceDensity_bounds hω hT hfin hϕ hCg
  obtain ⟨Cv, αv, hV⟩ := vp_bounds_long ω hω T hT W n fin hfin
  refine ⟨|Cσ 1| * (max C₀ 1 + |Cv|), fun f hf hf0 φ hφ N hN Kε hK t ht Z => ?_⟩
  have htm : t ∈ Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hεinv : (cutoffScale β N ^ 2)⁻¹ ≤ (N : ℝ) ^ (2 : ℕ) := by
    unfold cutoffScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_neg hN0.le,
      ← Real.rpow_natCast (N : ℝ) 2]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    push_cast
    linarith [hβ.2]
  obtain ⟨-, -, hRt⟩ := hR f hf hf0 φ hφ N hN
  have hscore : ∀ z, ‖score (referenceDensity ϕ Cg W fin φ N) t z‖ ≤ |Cσ 1| * N := by
    intro z
    have h := (hRt t htm).2.2.2.2.2.2.2.1 1 one_pos z
    rw [Real.rpow_one] at h
    calc _ ≤ Cσ 1 * N := le_trans (le_add_of_nonneg_right (norm_nonneg _)) h
      _ ≤ |Cσ 1| * N := by gcongr; exact le_abs_self _
  have hE : ∀ x, ‖selfField ω f t x‖ ≤ |Cv| :=
    fun x => ((hV f hf hf0 φ hφ).field_le t htm x).trans (le_abs_self _)
  have hF : ∀ i, ‖particleForce Kε Z i‖ ≤ max C₀ 1 * (N : ℝ) ^ (2 : ℕ) := by
    intro i
    unfold particleForce
    rw [norm_smul, norm_inv, Real.norm_natCast]
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      have h := Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := i)
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact_mod_cast h
    have hKb : ∀ x : Pos, ‖Kε x‖ ≤ max C₀ 1 * (N : ℝ) ^ (2 : ℕ) := fun x =>
      (hK.norm_le_of_long hω hε x).trans
        (mul_le_mul_of_nonneg_left hεinv (le_trans zero_le_one (le_max_right _ _)))
    have hsum : ‖∑ j ∈ Finset.univ.erase i, Kε ((Z i).1 - (Z j).1)‖ ≤
        ((Finset.univ.erase i).card : ℝ) * (max C₀ 1 * (N : ℝ) ^ (2 : ℕ)) := by
      refine (norm_sum_le _ _).trans ?_
      have h := Finset.sum_le_card_nsmul (Finset.univ.erase i)
        (fun j => ‖Kε ((Z i).1 - (Z j).1)‖) (max C₀ 1 * (N : ℝ) ^ (2 : ℕ))
        (fun j _ => hKb ((Z i).1 - (Z j).1))
      rwa [nsmul_eq_mul] at h
    have hM0 : 0 ≤ max C₀ 1 * (N : ℝ) ^ (2 : ℕ) :=
      mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (by positivity)
    calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, Kε ((Z i).1 - (Z j).1)‖
        ≤ (N : ℝ)⁻¹ * ((Finset.univ.erase i).card * (max C₀ 1 * (N : ℝ) ^ (2 : ℕ))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (N : ℝ)⁻¹ * (N * (max C₀ 1 * (N : ℝ) ^ (2 : ℕ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hM0) (by positivity)
      _ = max C₀ 1 * (N : ℝ) ^ (2 : ℕ) := by field_simp
  have hterm : ∀ i, |inner ℝ (score (referenceDensity ϕ Cg W fin φ N) t (Z i))
      (particleForce Kε Z i - selfField ω f t (Z i).1)| ≤
        |Cσ 1| * (max C₀ 1 + |Cv|) * (N : ℝ) ^ (3 : ℕ) := by
    intro i
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 := hscore (Z i)
    have h2 : ‖particleForce Kε Z i - selfField ω f t (Z i).1‖ ≤
        (max C₀ 1 + |Cv|) * (N : ℝ) ^ (2 : ℕ) := by
      refine (norm_sub_le _ _).trans ?_
      have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := one_le_pow₀ hN1
      nlinarith [hF i, hE (Z i).1, abs_nonneg Cv]
    calc _ ≤ (|Cσ 1| * N) * ((max C₀ 1 + |Cv|) * (N : ℝ) ^ (2 : ℕ)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = |Cσ 1| * (max C₀ 1 + |Cv|) * (N : ℝ) ^ (3 : ℕ) := by ring
  unfold longRcal
  rw [abs_neg]
  calc |∑ i, inner ℝ (score (referenceDensity ϕ Cg W fin φ N) t (Z i))
        (particleForce Kε Z i - selfField ω f t (Z i).1)|
      ≤ ∑ i : Fin N, |Cσ 1| * (max C₀ 1 + |Cv|) * (N : ℝ) ^ (3 : ℕ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hterm i)
    _ = |Cσ 1| * (max C₀ 1 + |Cv|) * (N : ℝ) ^ (4 : ℕ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### The analytic inputs (left to their own nodes) -/

/-- **Measurability of `R`** (B.2.1; rev3 L1509-1511: "the change is measurable"; G51): for the
data of §4, `Cb > 0`, admissible cutoff constants of `eq:inverse` and `N ≥ N₀`, for every
`IsShiftMap` `tl`, every `𝒢fun` with measurable membership, every particle flow `Ψ` and all
`M₀, M`, the function `R = logR` is jointly measurable. -/
def LogRMeasurableStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Cb : ℝ, 0 < Cb → ∃ c₁₀ θ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧
  ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ * c₁ →
  ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N →
    ∀ e : PairEnv, e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ →
    ∀ tl : ℝ → Config N → Config N, e.IsShiftMap Cb cc c₁ T N tl →
    ∀ 𝒢fun : ℝ → Config N → Finset (Fin N),
      (∀ i, MeasurableSet {q : ℝ × Config N | i ∈ 𝒢fun q.1 q.2}) →
    ∀ Ψ : ℝ → Config N → Config N, IsParticleFlow Kε Ψ → ∀ M₀ M : ℝ,
      Measurable (Function.uncurry (e.logR Cb cc N T M₀ M tl Ψ 𝒢fun))

/-- **`R` is measurable** (B.2.1; risk H). Informal proof: `R = M` off `regSet`, and
`R = min(Rlong, M)` on it. (i) `regSet` is measurable: the differentiability set of any function
and its `fderiv` are Borel (`measurableSet_of_differentiableAt`, `measurable_fderiv`); `tl` is
continuous on `[0, T] × Config N` (B.4.15 (0)), so with `tl` clamped in time the paths
`s ↦ tl(s, Ψ_{s-t} Z)` form a jointly continuous family and
`measurableSet_of_differentiableAt_with_param` applies at `s = t ∈ (0, T)`; `shiftCutoff` along the
trajectory is continuous in `(s, t, Z)` (`bPlusPair` is an integral of a continuous integrand,
`IsVlasovCharacteristic.continuous`), so `CutoffNear` is a countable union over `δ = 1/n` of
countable intersections over rational `s` of closed conditions; the differentiability sets of
`primP`, `weight`, `dik` are Borel and are composed with the continuous `(t, Z) ↦ (t, tl t Z)`.
(ii) `RlongAt` is measurable on `(0, T) × Config N`: `primB` and `primP` are jointly continuous in
`(t, z, z')` (translation to a base time, as `continuous_primPB_clamp` of rev4 with `g` in place
of `f`, B.2.8, B.2.9), so `gP, hP` are measurable (`measurable_fderiv_with_param`), `Bi` is a sum of
parametric integrals of measurable integrands, `eVelPath` is `measurable_deriv_with_param` of the
clamped paths minus the continuous `E_t`, and the membership of `𝒢fun` is measurable. -/
theorem logR_measurable : LogRMeasurableStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  obtain ⟨c₁₀, θ, hc₁₀, hθ, HA⟩ := P_locally_lipschitz ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  refine ⟨c₁₀, θ, hc₁₀, hθ, fun c₁ hc₁ hc₁le cc hcc hccle => ?_⟩
  obtain ⟨k, N₀, HA⟩ := HA c₁ hc₁ hc₁le cc hcc hccle
  refine ⟨N₀, fun f φ N Kε hS hN e he tl htl 𝒢fun h𝒢 Ψ hΨ M₀ M => ?_⟩
  have hN0 : (0 : ℝ) < N := by have := hS.two_le; positivity
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  obtain ⟨-, hΨc, -, hFc⟩ := hΨ.long_facts hε hS.kernel
  have htlc : ContinuousOn (fun q : ℝ × Config N => tl q.1 q.2)
      (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N))) := by
    subst he
    exact (HA f φ N Kε hS hN tl htl).1.continuousOn
  obtain ⟨hm0, hm1⟩ := measAux_mLong_mem hD.β_mem.1 hD.κ_mem.1 hS.two_le
  have hφc := e.measAux_continuous_φ hD hS he
  have hPB := e.measAux_continuous_primPB_clamp (T := T) hD hS he (l := mLong e.β e.κ N)
    (by subst he; exact hm0) (by subst he; exact hm1)
  have hχc : Continuous e.sctx.χ := by subst he; exact hD.profile.contDiff.continuous
  have hεe : 0 < cutoffScale e.β N := by subst he; exact hε
  have hN1 : 1 ≤ N := by have := hS.two_le; omega
  refine e.measAux_measurable_logR_of hD.T_pos.le htlc hΨ.zero hΨc ?_ h𝒢 hPB.1 hPB.2 ?_ ?_
    (fun s => e.sctx.measAux_continuous_shiftCutoff hφc hχc hεe hN1 s)
  · subst he
    exact hFc
  · intro i
    exact e.sctx.measAux_measurable_bRow hφc Cb (cutoffScale e.β N) (mLong e.β e.κ N) i
  · subst he
    exact hS.sol.field_continuous

/-- **The objects of the fixed-time identity are differentiable along almost every trajectory**
(B.2.1; rev3 L1509-1517: "all derivatives above can be taken almost everywhere ... the implicit
change ... has a Lipschitz inverse on the good image"): for a.e. `Z₀` and a.e. `t ∈ (0, T)`, if the
cutoff of `eq:inverse` is identically one near `t` along the trajectory, then `P^m, P^τ` (each
pair), the weights and `d_{ik}` are differentiable at `(t, tl(t, Φ_t Z₀))`. -/
def ExtraDiffAeStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Cb : ℝ, 0 < Cb → ∃ c₁₀ θ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧
  ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ * c₁ →
  ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N →
    ∀ e : PairEnv, e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ →
    ∀ tl : ℝ → Config N → Config N, e.IsShiftMap Cb cc c₁ T N tl →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ᵐ Z₀ ∂(volume : Measure (Config N)), ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
        e.CutoffNear Cb cc N Φ t (Φ t Z₀) → e.ExtraDiff N t (tl t (Φ t Z₀))

/-- **Differentiability along almost every trajectory** (B.2.1; risk H). Informal proof:
`(t, Z̃) ↦ P^l(t, z̃_i, z̃_j)`, `(t, Z̃) ↦ w_i(t, Z̃)` and `(t, z, z') ↦ d(t, z, z')` are locally
Lipschitz on `(0, T) × ·` (translation of the time integrals along the characteristics, which are
`C¹` with bounded derivatives, B.2.9; `K_ε` Lipschitz; `χ ∈ C²`), so by Rademacher the set
`NonDiff ⊆ (0, T) × Config N` where `ExtraDiff` fails is null (for `d_{ik}` use that the preimage
of a null set of `ℝ × Phase × Phase` under `(t, Z̃) ↦ (t, z̃_i, z̃_k)`, `i ≠ k`, is null).  Where the
cutoff is one at `(t, Z)`, `tl t Z` solves `ṽ = v + d(Z̃)`, so `(t, Z) = F(t, tl t Z)` with
`F(t, Z̃) = (t, S_t Z̃)`, `S_t Z̃ = Z̃ - (0, d(Z̃))` (`shiftInverse`), locally Lipschitz; hence
`{(t, Z) : cutoff one at (t, Z), (t, tl t Z) ∈ NonDiff} ⊆ F(NonDiff)` is null (Lipschitz images of
null sets in equal dimension are null).  Volume preservation of the flow and Fubini
(`ae_ae_flow_of_ae_prod`, applied to a measurable null superset) give the statement. -/
theorem extraDiff_ae_along_flow : ExtraDiffAeStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  refine ⟨1, 1, one_pos, one_pos, fun c₁ hc₁ hc₁le cc hcc hccle => ⟨0, ?_⟩⟩
  intro f φ N Kε hS hN e he tl htl Φ hΦ
  have hN0 : (0 : ℝ) < N := by have := hS.two_le; positivity
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  obtain ⟨-, hc, hmp, -⟩ := hΦ.long_facts hε hS.kernel
  exact e.measAuxAe_extraDiff_along_flow_of htl hΦ.zero hc hmp (e.measAuxAe_ae_extraDiff hD hS he)
    (e.measAuxAe_null_image_orig hD hS he)

/-- **The fixed-time clause of Proposition 5** (`eq:fixed`, rev3 L668-676, L1073-1446; B.2.1): for
the data of §4 there are `Cb > 0` and thresholds for the cutoff constants of `eq:inverse` such that
for admissible `c₁, cc` there are `σ > 0` (the loss of the row-good set `𝒢`), `C` and `c₁' > 0`
(independent of `A`, `C₁`, `C₂`), and for `A ≥ 1`, `C₁, C₂` an `N₀`, such that for `N ≥ N₀`, every
`IsShiftMap` `tl`, every maximal row-good `𝒢fun`, every particle flow `Ψ`, every `M₀ ≥ 0` and every
`M ≥ |𝓡| + M₀` on `[0, T]`, and every `t ∈ [0, T]`, the exceptional set `LogCorrectionBad` of
`eq:fixed` for `P = Pfull N tl`, `Q = flowDerivCap Kε P M₀`, `R = logR` has
`μ_t^{⊗N}`-measure `≤ e^{-Ap}`. -/
def FixedTimeCoreStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∃ Cb : ℝ, 0 < Cb ∧ ∃ c₁₀ θ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧
  ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ * c₁ →
  ∃ σ : ℝ, 0 < σ ∧ ∃ C c₁' : ℝ, 0 < c₁' ∧
  ∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N →
    ∀ e : PairEnv, e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ →
    ∀ tl : ℝ → Config N → Config N, e.IsShiftMap Cb cc c₁ T N tl →
    ∀ 𝒢fun : ℝ → Config N → Finset (Fin N), (∀ t Z, IsMaximalRowGood e N t Z σ (𝒢fun t Z)) →
    ∀ Ψ : ℝ → Config N → Config N, IsParticleFlow Kε Ψ →
    ∀ M₀ M : ℝ, 0 ≤ M₀ →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ Z : Config N, |longRcal ω f e.g Kε t Z| + M₀ ≤ M) →
    ∀ t ∈ Icc (0 : ℝ) T,
      Measure.pi (fun _ : Fin N => vlasovMeasure e.g t)
          (LogCorrectionBad ω f e.g Kε (e.Pfull N tl) (flowDerivCap Kε (e.Pfull N tl) M₀)
            (e.logR Cb cc N T M₀ M tl Ψ 𝒢fun) β κ C c₁' A C₁ C₂ t) ≤
        ENNReal.ofReal (Real.exp (-(A * pLong β κ N)))

/-- **`eq:fixed` from the pieces of §§3-4** (B.2.1; risk H). Informal proof (rev3 L1073-1446):
`Cb` is the constant of `hShift_dominated` (B.3.9), the thresholds are those of
`velocityChange_exists` (B.3.7); `σ ≤ σ₀` (B.3.7, B.3.9, B.3.10) is small against the `≪`
exponents of B.4.5, B.4.10-B.4.13; `C` is the constant of `pairtotal_bound` (B.4.5).  Fix `t`.
(a) Original variables: outside a set of measure `≤ e^{-2Ap}` (`rowsB_bound`, `quadrows_bound`,
`H_row_bound`, all with parameter `4A + 1`) `Z` is good for §3 (`ShiftGood`, enlarged `H⁺` rows);
then the cutoff is one at `Z` and, by continuity of `B⁺` along the trajectory and
`velocityChange_exists` (ii) with constant `2C_σ` and a trivial `eq:occ` (`C₂ ≥ N/log 2`), near `t`
(`CutoffNear`); `Z̃ = tl t Z` lies in `ShiftImage` and `S(Z̃) = Z` (`shiftImage_of_good`),
`eq:occ` persists with `K C₂`.  (b) New variables: outside a set of measure `≤ e^{-(4A+2)p}`
(pieces with parameter `4A + 2`: B.4.2, B.4.5, B.4.8-B.4.13 at `(C₁, K C₂)`; for B.4.13 the number
of bad colourings is `≤ 3^N N^{-20}`) all fixed-time estimates hold at `Z̃` for every `e` solving
`eq:res` (a solution exists: `eq:res` is a contraction since `∑_k J_{ik} ≪ 1`, B.4.2).
(c) Deterministic step at such `Z̃`: `|P| ≤ |P_0 - ∑ P^τ| + |∑ P^τ| + |T_1|` with
`|T_1| ≼ ∑ B_i² ≤ ∑ B_i(|e_i| + B_i) ≪ p` (B.4.10, B.4.5, B.4.11), so `|P| ≤ L^{-c₁'} p`.  At a
regular point (`regSet`; otherwise `R = M ≥ |𝓡| + |Q|`) with `Rlong < M`: `Q` is the derivative of
`s ↦ P(s, Ψ_{s-t} Z)`; `taylor_identity` (hypotheses from `referenceDensity_bounds` and the
transport `g_s ∘ φ_{s,t} = g_t`) gives `𝓡 - Q = taylorRHS - D(P_0 ∘ path)`; by `ExtraDiff` the
derivative of `P_0` splits into `𝔇_N(w_i w_j)(P^τ - P^m)` (B.4.9), `w_i w_j 𝔇_N P^τ` and
`(1 - w_i w_j) 𝔇_N P^m` (`pair_derivative`, B.4.12, with `e = eVelPath` satisfying `eq:res` by
`ei_decomposition`, B.4.1, `CutoffNear`); the `U` terms combine with `eq:replace` (B.4.11) into
`N⁻¹ ∑ U^{K_ε - K^τ}`, `≤ C A p` (B.4.5); `B^τ` is `≪ p` (B.4.5), `B^m` and the `g, h` terms on
pairs meeting `𝒢ᶜ` are `≤ Rlong` (`eq:R`), on `𝒢` they are the triple sums (B.4.12) whose average
over colourings is `27⁻¹`-proportional to `∑_ξ colourSumX` and `≤ p L^{-κ/4}` (B.4.13, the bad
colourings contributing `N^{-20}` times a polynomial bound, `eq:cap`).  (d) Transfer: the set of
`Z` failing (c) while good is contained in `S(S_new ∩ ShiftImage)` with `μ(S_new) ≤ e^{-(4A+2)p}`,
of measure `≤ e^{δp - (2A+1)p}` (`transfer_through_change`, B.3.10, `δ = 1/2`); the total is
`≤ e^{-Ap}` for `N ≥ N₀(A, C₁, C₂)`. -/
theorem fixed_time_core : FixedTimeCoreStatement :=
  fixedCore_main

end CoulombCutoff
