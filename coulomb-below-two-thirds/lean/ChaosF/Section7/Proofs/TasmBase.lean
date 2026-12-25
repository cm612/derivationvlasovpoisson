module

public import ChaosF.Section7.Proofs.TasmScale
public import ChaosF.Section7.Proofs.TclDeg
public import ChaosF.Section7.Proofs.TclFibre

/-! # Assembly lemmas, part 2 (prefix `tasm_`); import this file

A clause `OnArray … (∑ weights ≤ Λ₁ · target)` is proved with `tasm_onArray`, `tasm_sum_shell`,
`tasm_card_triples` / `tasm_weighted_triple` (file `TasmScale.lean`) and, here:
* `tasm_speed`, `tasm_rel_vel`: velocities on the reference paths;
* `tasm_triple_class`: the class lemma for triples (`tcl_class` + `tcl_triple_mass'`);
* `tasm_tri_degree`: the degree bound on a coarse list. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

/-! ## Velocities of the reference paths -/

/-- Speed drift of one path: `|v(t) - v(s)| ≤ C τ`. -/
theorem tasm_speed {N : ℕ} {F : Pred} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (w : Phase) (t : ℝ) (ht : t ∈ Icc F.α (F.α + scTau N))
    (hτpad : scTau N ≤ pad / 2) : ‖(F.E.φ t s w).2‖ ≤ ‖w.2‖ + Cf * scTau N := by
  have hp := h.env.data.pad_pos
  have hwin (u : ℝ) (hu : u ∈ Icc F.α (F.α + scTau N)) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start, hu.1], by linarith [h.ok.order, h.ok.stop, hu.2]⟩
  have hs : s ∈ Icc F.α (F.α + scTau N) := ⟨h.mem.1, by linarith [h.mem.2, h.ok.length]⟩
  have hd (u : ℝ) (hu : u ∈ Icc F.α (F.α + scTau N)) :
      HasDerivAt (fun u => (F.E.φ u s w).2) (E F.E.f u (F.E.φ u s w).1) u :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
      (h.env.flow.deriv s (hwin s hs) u (hwin u hu) _)
  have he (u : ℝ) (hu : u ∈ Icc F.α (F.α + scTau N)) (x : Pos) : ‖E F.E.f u x‖ ≤ Cf := by
    have hh := h.env.data.field_score_derivatives u (hwin u hu) (x, 0) 0 (by omega)
    simp only [norm_iteratedFDeriv_zero] at hh
    linarith [norm_nonneg (score F.E.f u (x, 0))]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => (F.E.φ u s w).2) (s := Icc F.α (F.α + scTau N)) (fun u hu => (hd u hu).hasDerivWithinAt)
    (fun u hu => he u hu _) (convex_Icc _ _) hs ht
  have h0 : (F.E.φ s s w).2 = w.2 := by rw [h.env.flow.self s (hwin s hs)]
  have h1 : ‖t - s‖ ≤ scTau N := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  rw [h0] at hmv
  have h2 := hmv.trans (mul_le_mul_of_nonneg_left h1 h.env.data.C_pos.le)
  linarith [norm_le_norm_add_norm_sub' (F.E.φ t s w).2 w.2]

/-- **Relative speed at a visit**: if the two paths are within `r` at time `t`, then
`|Δv(t)| ≤ 2 (|Δv(s)| + C τ r)`. -/
theorem tasm_rel_vel {N : ℕ} {F : Pred} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (w w' : Phase) (t r : ℝ) (ht : t ∈ Icc F.α (F.α + scTau N))
    (hτpad : scTau N ≤ pad / 2) (hτ : 0 ≤ scTau N) (hsmall : Cf * scTau N ^ 2 ≤ 1 / 2)
    (hvisit : ‖(F.E.φ t s w).1 - (F.E.φ t s w').1‖ ≤ r) :
    ‖(F.E.φ t s w).2 - (F.E.φ t s w').2‖ ≤ 2 * (‖w.2 - w'.2‖ + Cf * scTau N * r) := by
  have hp := h.env.data.pad_pos
  have hC := h.env.data.C_pos.le
  have hwin (u : ℝ) (hu : u ∈ Icc F.α (F.α + scTau N)) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start, hu.1], by linarith [h.ok.order, h.ok.stop, hu.2]⟩
  have hs : s ∈ Icc F.α (F.α + scTau N) := ⟨h.mem.1, by linarith [h.mem.2, h.ok.length]⟩
  have hI : uIcc s t ⊆ Icc F.α (F.α + scTau N) := uIcc_subset_Icc hs ht
  obtain ⟨x, hx⟩ : ∃ x : ℝ → Pos, x = fun u => (F.E.φ u s w).1 - (F.E.φ u s w').1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ → Pos, v = fun u => (F.E.φ u s w).2 - (F.E.φ u s w').2 := ⟨_, rfl⟩
  have hdx (u : ℝ) (hu : u ∈ uIcc s t) : HasDerivAt x (v u) u := by
    rw [hx, hv]
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
        (h.env.flow.deriv s (hwin s hs) u (hwin u (hI hu)) w)).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
        (h.env.flow.deriv s (hwin s hs) u (hwin u (hI hu)) w'))
  have hdv (u : ℝ) (hu : u ∈ uIcc s t) : HasDerivAt v
      (E F.E.f u (F.E.φ u s w).1 - E F.E.f u (F.E.φ u s w').1) u := by
    rw [hv]
    exact ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
        (h.env.flow.deriv s (hwin s hs) u (hwin u (hI hu)) w)).sub
      ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
        (h.env.flow.deriv s (hwin s hs) u (hwin u (hI hu)) w'))
  have hconv : Convex ℝ (uIcc s t) := convex_uIcc s t
  have hlen (u u' : ℝ) (hu : u ∈ uIcc s t) (hu' : u' ∈ uIcc s t) : ‖u' - u‖ ≤ scTau N := by
    have a := hI hu
    have b := hI hu'
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [a.2, b.1], by linarith [a.1, b.2]⟩
  obtain ⟨um, hum, hmax⟩ := isCompact_uIcc.exists_isMaxOn (s := uIcc s t) nonempty_uIcc
    (f := fun u => ‖v u‖) (fun u hu => (hdv u hu).continuousAt.norm.continuousWithinAt)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖v um‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ norm_nonneg _
  have hvM (u : ℝ) (hu : u ∈ uIcc s t) : ‖v u‖ ≤ M := hM ▸ hmax hu
  have hr : 0 ≤ r := (norm_nonneg _).trans hvisit
  have hxt : ‖x t‖ ≤ r := by rw [hx]; exact hvisit
  have hxu (u : ℝ) (hu : u ∈ uIcc s t) : ‖x u‖ ≤ r + M * scTau N := by
    have hmv := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := x) (f' := v) (fun u hu => (hdx u hu).hasDerivWithinAt) hvM right_mem_uIcc hu
    have := hmv.trans (mul_le_mul_of_nonneg_left (hlen t u right_mem_uIcc hu) hM0)
    linarith [norm_le_norm_add_norm_sub' (x u) (x t)]
  have ha (u : ℝ) (hu : u ∈ uIcc s t) :
      ‖E F.E.f u (F.E.φ u s w).1 - E F.E.f u (F.E.φ u s w').1‖ ≤ Cf * (r + M * scTau N) := by
    refine (sp_E_lip F.E.T pad Cf cf F.E.f h.env.data u (hwin u (hI hu)) _ _).trans
      (mul_le_mul_of_nonneg_left ?_ hC)
    have := hxu u hu
    rwa [hx] at this
  have hv0 : v s = w.2 - w'.2 := by
    rw [hv]
    change (F.E.φ s s w).2 - (F.E.φ s s w').2 = _
    rw [h.env.flow.self s (hwin s hs), h.env.flow.self s (hwin s hs)]
  have hkey (u : ℝ) (hu : u ∈ uIcc s t) : ‖v u‖ ≤ ‖w.2 - w'.2‖ + Cf * (r + M * scTau N) * scTau N := by
    have hmv := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := v) (fun u hu => (hdv u hu).hasDerivWithinAt) ha left_mem_uIcc hu
    have := hmv.trans (mul_le_mul_of_nonneg_left (hlen s u left_mem_uIcc hu)
      (mul_nonneg hC (add_nonneg hr (mul_nonneg hM0 hτ))))
    rw [← hv0]
    linarith [norm_le_norm_add_norm_sub' (v u) (v s)]
  have hMb : M ≤ 2 * (‖w.2 - w'.2‖ + Cf * scTau N * r) := by
    have h1 := hkey um hum
    rw [← hM] at h1
    have h2 := mul_le_mul_of_nonneg_right hsmall hM0
    nlinarith
  have := (hvM t right_mem_uIcc).trans hMb
  rwa [hv] at this

/-! ## The class lemma for triples -/

/-- The class of marks: coarse speeds, launch velocity difference of the marks `0, 2` at most `V`, and a visit of
the path `2` to the path `0` within `r` at a time of `[t₁, t₂]`. -/
def tasm_Q (F : Pred) (N : ℕ) (s t₁ t₂ r V : ℝ) (w : Fin 3 → Phase) : Prop :=
  (∀ k, ‖(w k).2‖ ≤ logScale N ^ 2) ∧ ‖(w 0).2 - (w 2).2‖ ≤ V ∧
    ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s (w 0)).1 - (F.E.φ t s (w 2)).1‖ ≤ r

/-- **Class lemma for triples** (`tcl_class` + `tcl_triple_mass'`): finitely many classes `e` with radius `r e`,
launch velocity bound `V e`, fibre speed `U e ≥ 2 (V e + C τ r e)` and time window `[t₁ e, t₂ e]`.  After removal of
`C L^m p` labels, a family of fine triples of the class `e` at the shell `z` with degree at most `D` has at most
`C L^m (z/R)² N³ τ R² (t₂-t₁) r² U min(1,U³) D` members. -/
theorem tasm_triple_class (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (q₀ : ℕ) (C₁ : ℝ) (m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N →
      F.Setup (L.I.from' back) P Bs T pad Cf cf N → L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ → (Fintype.card ι : ℝ) ≤ C₁ * (Real.log N) ^ m₁ →
      ∀ (t₁ t₂ r V U : ι → ℝ),
        (∀ e, F.α ≤ t₁ e ∧ t₁ e ≤ t₂ e ∧ t₂ e ≤ F.α + scTau N ∧ 0 < r e ∧ 0 < U e ∧ r e ≤ (t₂ e - t₁ e) * U e ∧
          2 * (V e + Cf * scTau N * r e) ≤ U e) →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' back) N) G ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
            ∀ e, ∀ z ∈ shells F.E N, ∀ 𝒮 : Finset (Fin 3 → Fin N),
              (∀ τ ∈ 𝒮, ∀ i, τ i ∉ O) →
              (∀ τ ∈ 𝒮, Function.Injective τ ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧
                tasm_Q F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (V e) fun k => Z (τ k)) →
              ∀ D : ℕ, (∀ v : Fin N, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ D) →
                (𝒮.card : ℝ) ≤ C * logScale N ^ m * (z / scRf N) ^ 2 *
                  ((N : ℝ) ^ 3 * scTau N * scRf N ^ 2 * ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) * D := by
  obtain ⟨Ct, hCt, m, N₁, hcl⟩ := tcl_class P hP Bs T pad Cf cf κ hκ 1 a ha q₀ C₁ m₁
  obtain ⟨Cm, hCm, N₂, hmass⟩ := tcl_triple_mass' P hP Bs T pad Cf cf
  obtain ⟨N₃, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₄, hscales⟩ := pth_work_scales Cf
  obtain ⟨N₅, hR⟩ := tasm_pow_le 20 (-501919) (-100194) (by norm_num)
  refine ⟨Ct * (Cm + 1), by positivity, m + 8, N₁ + N₂ + N₃ + N₄ + N₅ + 3, ?_⟩
  intro F N L back hN hS ha1 hab hbT hTθ ι _ hι hιlog t₁ t₂ r V U hpar
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨hL1, hlogL, -⟩ := tasm_logScale N h3
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hτ1 : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hRf : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτpad := (hpad F N (L.I.from' back) (by omega) hS).1
  have hsmall := (hscales N (by omega) hS.two).1
  have hCf := hS.env.data.C_pos
  have hCτ : Cf * scTau N ≤ 1 / 4 := by
    have hB1 : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
    have : 0 ≤ scRf N / scTau N := div_nonneg hRf.le hτ.le
    linarith
  have hCτ2 : Cf * scTau N ^ 2 ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hτ1 (mul_nonneg hCf.le hτ.le)
    nlinarith
  have h20 : 20 * scRf N ≤ scTau N := hR N (by omega)
  have hwin : Icc F.α F.θ ⊆ Icc F.α (F.α + scTau N) :=
    fun _ ht => ⟨ht.1, by linarith [ht.2, hS.ok.length]⟩
  have hs : L.I.from' back ∈ paddedWindow F.E.T pad := by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hS.mem.1], by linarith [hS.ok.stop, hS.mem.2]⟩
  have hI : ∀ e, Icc (t₁ e) (t₂ e) ⊆ paddedWindow F.E.T pad := fun e t ht => by
    have hp := hS.env.data.pad_pos
    obtain ⟨h1, _, h2, _⟩ := hpar e
    exact ⟨by linarith [hS.ok.start, ht.1], by linarith [hS.ok.order, hS.ok.stop, ht.2]⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ι → ℝ, M = fun e => (N : ℝ) ^ 3 * (Cm * scTau N * scRf N ^ 2 * (logScale N ^ 2) ^ 4 *
      ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) := ⟨_, rfl⟩
  have hfac : ∀ e, 0 ≤ (t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)) := fun e => by
    obtain ⟨_, h12, _, _, hU, _, _⟩ := hpar e
    exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg hU.le (le_min zero_le_one (pow_nonneg hU.le 3)))
  have hcond : ∀ e : ι, MeasurableSet {w | tasm_Q F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (V e) w} ∧
      (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → tasm_Q F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (V e) w →
        tasm_Q F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (V e)
          (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
      0 ≤ M e ∧
      (N : ℝ≥0∞) ^ (1 + 2) * (Measure.pi fun _ : Fin (1 + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
        {w | tasm_Q F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (V e) w ∧
          scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N}
        ≤ ENNReal.ofReal (M e) := by
    intro e
    obtain ⟨hα, h12, hτ2, hr, hU, hrU, hVU⟩ := hpar e
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsp : MeasurableSet {w : Fin 3 → Phase | ∀ k, ‖(w k).2‖ ≤ logScale N ^ 2} := by
        have : {w : Fin 3 → Phase | ∀ k, ‖(w k).2‖ ≤ logScale N ^ 2} =
            ⋂ k, {w | ‖(w k).2‖ ≤ logScale N ^ 2} := by
          ext w; simp
        rw [this]
        exact MeasurableSet.iInter fun k =>
          measurableSet_le (measurable_pi_apply k).snd.norm measurable_const
      have hV : MeasurableSet {w : Fin 3 → Phase | ‖(w 0).2 - (w 2).2‖ ≤ V e} :=
        measurableSet_le ((measurable_pi_apply (0 : Fin 3)).snd.sub
          (measurable_pi_apply (2 : Fin 3)).snd).norm measurable_const
      have hvis : MeasurableSet {w : Fin 3 → Phase | ∃ t ∈ Icc (t₁ e) (t₂ e),
          ‖(F.E.φ t (L.I.from' back) (w 0)).1 - (F.E.φ t (L.I.from' back) (w 2)).1‖ ≤ r e} := by
        -- the visit without speed restriction is a countable union of restricted visits
        have hm : ∀ n : ℕ, MeasurableSet {x : Phase × Phase | ∃ t ∈ Icc (t₁ e) (t₂ e),
            ‖(F.E.φ t (L.I.from' back) x.1).1 - (F.E.φ t (L.I.from' back) x.2).1‖ ≤ r e ∧
            ‖(F.E.φ t (L.I.from' back) x.1).2 - (F.E.φ t (L.I.from' back) x.2).2‖ ≤ n} := fun n =>
          tcl_visit_meas hS.env.flow hs (t₁ e) (t₂ e) (r e) n (hI e)
        have hU' : MeasurableSet (⋃ n : ℕ, {x : Phase × Phase | ∃ t ∈ Icc (t₁ e) (t₂ e),
            ‖(F.E.φ t (L.I.from' back) x.1).1 - (F.E.φ t (L.I.from' back) x.2).1‖ ≤ r e ∧
            ‖(F.E.φ t (L.I.from' back) x.1).2 - (F.E.φ t (L.I.from' back) x.2).2‖ ≤ n}) :=
          MeasurableSet.iUnion hm
        have h02 : Measurable (fun w : Fin 3 → Phase => (w (0 : Fin 3), w (2 : Fin 3))) :=
          (measurable_pi_apply (0 : Fin 3)).prodMk (measurable_pi_apply (2 : Fin 3))
        refine (congrArg MeasurableSet ?_).mp (hU'.preimage h02)
        ext w
        simp only [Set.preimage_iUnion, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨n, t, ht, h1, -⟩
          exact ⟨t, ht, h1⟩
        · rintro ⟨t, ht, h1⟩
          obtain ⟨n, hn⟩ := exists_nat_ge
            ‖(F.E.φ t (L.I.from' back) (w 0)).2 - (F.E.φ t (L.I.from' back) (w 2)).2‖
          exact ⟨n, t, ht, h1, hn⟩
      exact hsp.inter (hV.inter hvis)
    · rintro w ξ - ⟨hsp, hV, hvis⟩
      have h0 : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 0 = w 0 :=
        Function.update_of_ne (by decide) _ _
      have h2 : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 2 = w 2 :=
        Function.update_of_ne (by decide) _ _
      refine ⟨fun k => ?_, by rwa [h0, h2], by rwa [h0, h2]⟩
      by_cases hk : k = 1
      · subst hk; rw [Function.update_self]; exact hsp 1
      · rw [Function.update_of_ne hk]; exact hsp k
    · rw [hMdef]
      exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCm.le hτ.le)
        (sq_nonneg _)) (pow_nonneg (by positivity) _)) (hfac e))
    · have hsub : {w : Fin 3 → Phase | tasm_Q F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (V e) w ∧
          scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N} ⊆
          tcl_triple_set F N (L.I.from' back) F.α (F.α + scTau N) (t₁ e) (t₂ e) (r e) (U e) (logScale N ^ 2) := by
        rintro w ⟨⟨hsp, hV, t', ht', hvis⟩, -, t, ht, -, -, hx⟩
        refine ⟨⟨t, hwin ht, hx, ?_⟩, ⟨t', ht', hvis, ?_⟩⟩
        · have h0 := tasm_speed (L.I.from' back) P Bs T pad Cf cf hS (w 0) t (hwin ht) hτpad
          have h1 := tasm_speed (L.I.from' back) P Bs T pad Cf cf hS (w 1) t (hwin ht) hτpad
          exact (norm_sub_le _ _).trans (by linarith [hsp 0, hsp 1])
        · have ht'' : t' ∈ Icc F.α (F.α + scTau N) := ⟨hα.trans ht'.1, ht'.2.trans hτ2⟩
          have := tasm_rel_vel (L.I.from' back) P Bs T pad Cf cf hS (w 0) (w 2) t' (r e) ht'' hτpad hτ.le
            hCτ2 hvis
          exact this.trans (by linarith)
      have hm := (hmass F N (L.I.from' back) F.α (F.α + scTau N) (t₁ e) (t₂ e) (r e) (U e) (logScale N ^ 2)
        (by omega) hS le_rfl (by linarith) le_rfl hL2
        (by
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 * logScale N ^ 2 by linarith) hτ.le
          rw [add_sub_cancel_left]; linarith)
        hα h12 hτ2 hr hU hrU).2
      rw [add_sub_cancel_left] at hm
      have hm' := mul_le_mul_right ((measure_mono hsub).trans hm) ((N : ℝ≥0∞) ^ (1 + 2))
      refine hm'.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _), hMdef]
  obtain ⟨G, hG, hGp⟩ := hcl F N L back (by omega) hS ha1 hab hbT hTθ ι hι hιlog
    (fun e w => tasm_Q F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (V e) w)
    (fun e w => tasm_Q F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (V e) w) M hcond
  refine ⟨G, hG, fun Z hZ => ?_⟩
  obtain ⟨O, hO, hcount⟩ := hGp Z hZ
  have hlog0 : 0 ≤ Real.log N := zero_le_one.trans (tcl_log_ge_one N h3)
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans (tut_log_le_p N (by omega)).2
  have hCC : Ct ≤ Ct * (Cm + 1) := le_mul_of_one_le_right hCt.le (by linarith)
  refine ⟨O, hO.trans ?_, fun e z hz 𝒮 hlab hmem D hD => ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ hp0
    exact mul_le_mul hCC ((pow_le_pow_left₀ hlog0 hlogL m).trans (pow_le_pow_right₀ hL1 (by omega)))
      (pow_nonneg hlog0 _) (by positivity)
  · refine (hcount e z hz 𝒮 hlab hmem D hD).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (z / scRf N) ^ 2 * ((N : ℝ) ^ 3 * scTau N * scRf N ^ 2 *
        ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by
      rw [hX]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hτ.le)
        (sq_nonneg _)) (hfac e))
    have e1 : Ct * ((z / scRf N) ^ 2 * M e) = (Ct * Cm) * (logScale N ^ 8 * X) := by rw [hX, hMdef]; ring
    have e2 : Ct * (Cm + 1) * logScale N ^ (m + 8) * (z / scRf N) ^ 2 *
        ((N : ℝ) ^ 3 * scTau N * scRf N ^ 2 * ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3))))
        = (Ct * (Cm + 1) * logScale N ^ m) * (logScale N ^ 8 * X) := by rw [hX, pow_add]; ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hL0 _) hX0)
    calc Ct * Cm ≤ Ct * (Cm + 1) * 1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) hCt.le
      _ ≤ Ct * (Cm + 1) * logScale N ^ m :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) (by positivity)

/-! ## The degree bound -/

/-- The degree of the triples `Fine(i,j)`, `i,k` within `20R`, on a coarse list: at most `3 (C₀+1)² L^{2 m₀}`. -/
theorem tasm_tri_degree {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf κ z C₀ Λ : ℝ) (m₀ : ℕ) (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hκ : 0 ≤ κ) (hκρ : κ * scRho N ≤ scRf N) (hzρ : z ≤ scRho N) (hC₀ : 0 ≤ C₀) (h1 : 1 ≤ logScale N)
    (S' : Finset (Fin N)) (hCo : F.Coarse (L.I.from' back) Z 20 (C₀ * logScale N ^ m₀) S') (S : Finset (Fin N))
    (hSS : S ⊆ S') (r : Fin N → Fin N → Fin N → Prop)
    (hr : ∀ i j k, r i j k → ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i k t).1‖ ≤ 20 * scRf N) (v : Fin N) :
    ((tasm_tri S (Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T')) r).filter fun τ => ∃ i, τ i = v).card ≤
        3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2 ∧
      ((3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2 : ℕ) : ℝ) ≤ 3 * (C₀ + 1) ^ 2 * logScale N ^ (2 * m₀) := by
  have hsb : L.I.from' back ≤ L.I.b := by
    unfold Step.from'
    split_ifs
    exacts [le_rfl, hL.order]
  refine ⟨?_, ?_⟩
  · refine tcl_degree F L back Z P Bs T pad Cf cf κ z (C₀ * logScale N ^ m₀) hS hκ hκρ hzρ
      ⟨hL.start, (hL.order.trans hL.suffix).trans hL.stop⟩ hL.order hsb hL.suffix hL.stop S' hCo S hSS _
      (fun τ hτ => ?_) v
    obtain ⟨hinj, hmem, hp, hm⟩ := tasm_mem_tri.1 hτ
    exact ⟨hinj, hmem, hp, hr _ _ _ hm⟩
  · have hx : 0 ≤ C₀ * logScale N ^ m₀ := mul_nonneg hC₀ (pow_nonneg (zero_le_one.trans h1) _)
    have h2 : (⌈C₀ * logScale N ^ m₀⌉₊ : ℝ) ≤ (C₀ + 1) * logScale N ^ m₀ := by
      have h3 := (Nat.ceil_lt_add_one hx).le
      have h4 : 1 ≤ logScale N ^ m₀ := one_le_pow₀ h1
      linarith
    have h5 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
    rw [mul_pow, ← pow_mul, mul_comm m₀ 2] at h5
    push_cast
    linarith

end ChaosF.Proofs
